import PriceOfLocality.FTrigBase
import PriceOfLocality.FDFTOrtho

/-! Uniqueness of the amplitude coefficients, using just m+1 angles. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N m : ℕ}

theorem amp_zero {U : Fin (m+1) → Op N} (h : ∀ x, amp U x = 0) :
    ∀ j, U j = 0 := by
  have hs (i : Fin (m+1)) : ∑ j, coeff j i • U j = 0 := by
    have he (j : Fin (m+1)) : coeff j i =
        (Real.sqrt ((m+1 : ℕ) : ℝ) : ℂ)⁻¹ * wave (angle i * j.val) := by
      rw [coeff_swap, coeff, div_eq_inv_mul]
    simp only [he, mul_smul, ← smul_sum]
    rw [← amp, h, smul_zero]
  intro k
  have hh : ∑ i, star (coeff k i) • ∑ j, coeff j i • U j = 0 := by simp [hs]
  simp only [smul_sum, smul_smul] at hh
  rw [sum_comm] at hh
  simp only [← sum_smul, coeff_ortho, ite_smul, one_smul, zero_smul] at hh
  simpa using hh

end PriceOfLocality.RingCAR
