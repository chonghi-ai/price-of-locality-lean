import PriceOfLocality.JRates

/-! Estimates uniform for the two choices of b in the proof of (2.10).
The core data are held fixed as x tends to infinity. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Set Filter Topology

theorem scale_threshold {a d T F K L : ℝ} (ha : a < T) (hd : d < F) (_hL : 0 < L) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ x ∧
      a*(x+log x+log L)+K ≤ T*x ∧
      d*(x+log x+log L)^2 + K*(1+(x+log x+log L)) ≤ F*x^2 := by
  have hl : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hr : Tendsto (fun x : ℝ => 1 + log x / x + log L / x) atTop (𝓝 1) := by
    simpa using (hl.const_add 1).add (tendsto_id.const_div_atTop (log L))
  have hi : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_id.const_div_atTop 1
  have hm : Tendsto (fun x : ℝ => a*(1+log x/x+log L/x)+K/x) atTop (𝓝 a) := by
    simpa using (hr.const_mul a).add (tendsto_id.const_div_atTop K)
  have hc : Tendsto (fun x : ℝ => d*(1+log x/x+log L/x)^2+
      K*((1/x+(1+log x/x+log L/x))*(1/x))) atTop (𝓝 d) := by
    simpa using ((hr.pow 2).const_mul d).add (((hi.add hr).mul hi).const_mul K)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1:ℝ), hm.eventually_lt_const ha,
    hc.eventually_lt_const hd] with x hx h1 h2
  have hxp : 0 < x := zero_lt_one.trans_le hx
  have h1' := mul_le_mul_of_nonneg_right h1.le hxp.le
  have h2' := mul_le_mul_of_nonneg_right h2.le (sq_nonneg x)
  have heq : 1 + log x/x + log L/x = (x+log x+log L)/x := by
    rw [add_div, add_div, div_self hxp.ne']
  rw [heq, add_mul, mul_assoc, div_mul_cancel₀ _ hxp.ne', div_mul_cancel₀ _ hxp.ne'] at h1'
  rw [heq, ← add_div, div_pow, ← div_eq_mul_one_div,
    add_mul] at h2'
  refine ⟨hx,h1',?_⟩
  apply le_trans (le_of_eq ?_) h2'
  field_simp

theorem uniform_budget {a d T F K L : ℝ} (ha : 0 < a) (hd : 0 < d)
    (haT : a < T) (hdF : d < F) (hK : 0 < K) (hL : 0 < L) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ x ∧
    ∀ b : ℝ, 1 ≤ b → b ≤ L * exp x * x →
      a*log b+K ≤ T*x ∧ d*(log b)^2 + K*(1+log b) ≤ F*x^2 := by
  obtain ⟨X,H⟩ := scale_threshold (K := K) haT hdF hL
  refine ⟨X,fun x hx => ⟨(H x hx).1,fun b hb hbx => ?_⟩⟩
  obtain ⟨hx1,h1,h2⟩ := H x hx
  have hxp := zero_lt_one.trans_le hx1
  have hu := log_le_log (zero_lt_one.trans_le hb) hbx
  rw [log_mul (by positivity) hxp.ne',log_mul hL.ne' (exp_pos _).ne',log_exp] at hu
  have hv : log b ≤ x + log x + log L := by linarith
  exact ⟨(add_le_add (mul_le_mul_of_nonneg_left hv ha.le) (le_refl K)).trans h1,
    (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hb) hv 2) hd.le)
      (mul_le_mul_of_nonneg_left (by gcongr) hK.le)).trans h2⟩

end PriceOfLocality.Joint
