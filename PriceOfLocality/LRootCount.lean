import PriceOfLocality.LRootMass

/-! Estimates with multiplicity used in (5.3) and (5.5). -/
noncomputable section
namespace PriceOfLocality.Lower
open Real ComplexConjugate

theorem mass_nonneg {s : Multiset ℂ} (hs : ∀ z ∈ s, z ≠ 0) {R : ℝ} (hR : 0 < R) :
    0 ≤ mass s R := by
  rw [← count_integral hs hR]
  exact intervalIntegral.integral_nonneg hR.le (fun _ hr => div_nonneg (Nat.cast_nonneg _) hr.1)

theorem count_le_mass (s : Multiset ℂ) (hs : ∀ z ∈ s, z ≠ 0) {R : ℝ} (hR : 0 < R) :
    (count s R : ℝ) ≤ mass s (exp 1 * R) := by
  have hlt : R < exp 1 * R := lt_mul_of_one_lt_left hR (one_lt_exp_iff.mpr zero_lt_one)
  induction s using Multiset.induction_on with
  | empty => simp [count, mass, near]
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    have hz := norm_pos_iff.mpr hs.1
    specialize ih hs.2
    by_cases h : ‖z‖ < R
    · have hlog : 1 ≤ log (exp 1 * R / ‖z‖) :=
        (le_log_iff_exp_le (by positivity)).mpr
          ((le_div_iff₀ hz).mpr (mul_le_mul_of_nonneg_left h.le (exp_pos _).le))
      simp [count, near, mass, h, h.trans hlt]
      exact (add_le_add ih hlog).trans_eq (add_comm _ _)
    · by_cases h' : ‖z‖ < exp 1 * R
      · have hn := log_nonneg ((one_le_div hz).mpr h'.le)
        simp [count, near, mass, h, h']
        exact ih.trans (le_add_of_nonneg_left hn)
      · simpa [count, mass, near, h, h'] using ih

theorem near_conj_bound (s : Multiset ℂ) {R : ℝ} (_hR : 0 < R) :
    ‖((near s R).map (fun z => conj z)).sum‖ ≤ R * count s R := by
  induction s using Multiset.induction_on with
  | empty => simp [count, near]
  | cons z s ih =>
    by_cases h : ‖z‖ < R
    · simp [count, near, h, mul_add]
      apply (norm_add_le _ _).trans
      rw [Complex.norm_conj, add_comm]
      exact add_le_add ih h.le
    · simpa [count, near, h] using ih

end PriceOfLocality.Lower
