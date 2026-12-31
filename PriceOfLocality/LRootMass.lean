import PriceOfLocality.LRootBase
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The weighted counting identity (5.1), including boundary roots. -/
noncomputable section
namespace PriceOfLocality.Lower
open MeasureTheory Set

theorem count_cons_div (z : ℂ) (s : Multiset ℂ) :
    (fun r : ℝ => (count (z ::ₘ s) r : ℝ)/r) =
    (fun r : ℝ => (Ioi ‖z‖).indicator (fun x => x⁻¹) r + (count s r : ℝ)/r) := by
  funext r
  by_cases h : ‖z‖ < r
  · simp [count, near, h, indicator_of_mem, add_div, add_comm]
  · simp [count, near, h]

theorem count_term_integrable {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    IntervalIntegrable ((Ioi a).indicator fun x : ℝ => x⁻¹) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le, IntegrableOn,
      integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, inter_comm, Ioc_inter_Ioi,
      max_eq_right ha.le]
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a R) :=
    continuousOn_id.inv₀ (fun _ hx => (ha.trans_le hx.1).ne')
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem count_integrable {s : Multiset ℂ} (hs : ∀ z ∈ s, z ≠ 0) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun r : ℝ => (count s r : ℝ)/r) volume 0 R := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [count, near, Multiset.filter_zero, Multiset.card_zero, Nat.cast_zero, zero_div]
    exact intervalIntegrable_const
  | cons z s ih =>
    rw [count_cons_div]
    simp only [Multiset.forall_mem_cons] at hs
    exact (count_term_integrable (norm_pos_iff.mpr hs.1) hR).add (ih hs.2)

theorem count_integral {s : Multiset ℂ} (hs : ∀ z ∈ s, z ≠ 0) {R : ℝ} (hR : 0 < R) :
    (∫ r in (0:ℝ)..R, (count s r : ℝ)/r) = mass s R := by
  induction s using Multiset.induction_on with
  | empty => simp [count, near, mass]
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    have hz := norm_pos_iff.mpr hs.1
    rw [count_cons_div,
        intervalIntegral.integral_add (count_term_integrable hz hR) (count_integrable hs.2 hR),
        ih hs.2, intervalIntegral.integral_of_le hR.le,
        setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hz.le]
    by_cases h : ‖z‖ < R
    · rw [← intervalIntegral.integral_of_le h.le, integral_inv_of_pos hz hR]
      simp [mass, near, h]
    · rw [Ioc_eq_empty h, setIntegral_empty]
      simp [mass, near, h]

end PriceOfLocality.Lower
