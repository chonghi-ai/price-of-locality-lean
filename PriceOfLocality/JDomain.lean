import PriceOfLocality.JMain
import PriceOfLocality.U1Limits

/-! Non-vacuity of the strict-slack family and the joint parameter range. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Set Filter Topology

theorem slack_exists {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) :
    ∃ h δ₀ : ℝ, 0 < h ∧ U1.delta h < δ₀ ∧ δ₀ < δ ∧
      ∀ b : ℝ, 1 ≤ b → ∃ (m : ℕ) (q o : Polynomial ℝ),
        1 ≤ m ∧ PolFeasible m δ₀ b q o ∧ 0 < gap q := by
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := eventually_mem_nhdsWithin
  obtain ⟨h,hh,ht⟩ := (he.and (U1.delta_zero_limit.eventually_lt_const hd)).exists
  obtain ⟨d,hr,hs⟩ := exists_between ht
  refine ⟨h,d,hh,hr,hs,fun b hb => ?_⟩
  have hf := U3.accurate hh hr (hs.trans hu) b hb
  refine ⟨_,_,_,?_,hf,?_⟩
  · have hn := U3.coreSize_one h d
    omega
  · rw [← hf.lift_extrema.2.2]
    exact hf.toCirc.gap_mem.1

theorem sample_region (hs : Lower.separation Ell.mu) (hp : Ell.thetaProduct)
    (hn : Ell.thetaNome) {δ A : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (ha : 2*coeff δ < A) :
    ∃ X : ℝ, ∀ (x : ℝ) (m : ℕ), X ≤ x → 1 ≤ m → A*x ≤ m →
      log ((m * exp x) / (m:ℝ)) = x ∧
      0 < circValue m δ (m*exp x) ∧ circValue m δ (m*exp x) < 1 := by
  have hc := coeff_pos hd hu
  have he : 0 < coeff δ / 2 := by positivity
  obtain ⟨X,L⟩ := lower_rate hs hd hu _ he
  obtain ⟨Y,U⟩ := upper_rate hp hn hd hu _ ha _ he
  refine ⟨max 1 (max X Y), fun x m hx hm hmA => ?_⟩
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hb := mul_pos hm0 (exp_pos x)
  have hl : log ((m * exp x) / (m:ℝ)) = x := by
    rw [mul_div_cancel_left₀ _ hm0.ne', log_exp]
  obtain ⟨hx1,hX,hY⟩ := (show 1 ≤ x ∧ X ≤ x ∧ Y ≤ x by simpa only [max_le_iff] using hx)
  have hlow := L m _ hm hb (hX.trans hl.ge)
  have hupp := U m _ hm hb (hY.trans hl.ge) (by rwa [hl])
  rw [hl] at hlow
  refine ⟨hl,(exp_pos _).trans_le hupp,hlow.trans_lt (exp_lt_one_iff.mpr ?_)⟩
  have hxp := zero_lt_one.trans_le hx1
  exact neg_neg_of_pos (mul_pos (by linarith) (by positivity))

end PriceOfLocality.Joint
