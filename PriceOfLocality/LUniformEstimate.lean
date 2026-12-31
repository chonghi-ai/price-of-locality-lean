import PriceOfLocality.LUniformChoice

/-! Real variable estimates for Corollary 5.6. All thresholds are chosen
before the polynomial pair and the joint parameters m, β. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Set Filter Topology

theorem uniform_threshold {C c ε : ℝ} (D : ℝ)
    (he : 0 < ε) (hc : c - ε/2 < C) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ x ∧
    (c-ε)*x^2 ≤ (c+1)*x^2 - log 2 ∧
    (c-ε)*x^2 ≤ C * (max (x - 2*log x - D) 0)^2 - (1 + log 2) := by
  have hlog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hpow : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hlow : Tendsto (fun x : ℝ =>
      C * (max (1 - 2*(log x/x) - D/x) 0)^2 - (1+log 2) / x^2) atTop (𝓝 C) := by
    have hD : Tendsto (fun x : ℝ => D/x) atTop (𝓝 0) := tendsto_id.const_div_atTop D
    have h := (((((hlog.const_mul 2).const_sub 1).sub hD).max
      (tendsto_const_nhds (x := (0:ℝ)))).pow 2).const_mul C
    simpa using (h.sub (hpow.const_div_atTop (1+log 2)))
  have hhigh : Tendsto (fun x : ℝ => c+1 - log 2/x^2) atTop (𝓝 (c+1)) := by
    simpa using (hpow.const_div_atTop (log 2)).const_sub (c+1)
  apply eventually_atTop.mp
  apply ((eventually_ge_atTop (1:ℝ)).and
    ((hhigh.eventually_const_lt (show c-ε < c+1 by linarith)).and
    (hlow.eventually_const_lt (show c-ε < C by linarith)))).mono
  rintro x ⟨hx,hH,hL⟩
  have hx' : 0 < x := by linarith
  refine ⟨hx,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right hH.le (sq_nonneg x)).trans
    rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hx'.ne')]
  · have hmx :
        max (1-2*(log x/x)-D/x) 0 = max (x-2*log x-D) 0 / x := by
      rw [← max_div_div_right hx'.le, zero_div,sub_div,sub_div,div_self hx'.ne',mul_div_assoc]
    rw [hmx] at hL
    apply (mul_le_mul_of_nonneg_right hL.le (sq_nonneg x)).trans
    rw [sub_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hx'.ne'),div_pow,mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hx'.ne')]

theorem thermalLog_lower {δ κ η T x Y : ℝ} (hs : 0 < cutS δ κ) (he : 0 < η)
    (ht : 0 ≤ T) (hx : 1 ≤ x) (hy : 0 ≤ Y) (hb : Y ≤ T*x^2) :
    max (x - 2*log x - log (cutS δ κ * (6.23*T+10.35) / η)) 0 ≤
    thermalLog x Y δ κ η 1 := by
  have hx' : 0 < x := by linarith
  have hB : 6.23*Y+10.35 ≤ x^2*(6.23*T+10.35) := by
    linarith only [hb,one_le_pow₀ hx (n := 2)]
  have hr : cutS δ κ * (6.23*Y+10.35) / η ≤
      x^2 * (cutS δ κ * (6.23*T+10.35) / η) := by
    rw [← mul_div_assoc, mul_left_comm (x^2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hs.le) he.le
  have h := log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h
  rw [thermalLog,mul_one,mul_one]
  exact max_le_max_right _ (by linarith only [h])

end PriceOfLocality.Lower
