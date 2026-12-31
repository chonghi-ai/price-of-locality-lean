import PriceOfLocality.FProduct
import PriceOfLocality.FDFT

/-! Covariance with the Fourier orientation and normalization of Lemma 3.1.
The trace identity does not divide by any occupation or vacancy probability. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

theorem mode_cov (n : Fin N → ℝ) (i j : Fin N) :
    ev (density n) (star (ann i) * ann j) = if j = i then (n i:ℂ) else 0 := by
  by_cases h : j = i
  · subst j
    rw [if_pos rfl,occupation]
  have t := ev_cycle (block_shift n j) (star (ann i))
  have e := ann_star_anti j i
  rw [if_neg h] at e
  rw [eq_sub_of_add_eq e, ev_sub, show ev (density n) 0 = 0 by simp [ev]] at t
  rw [if_neg h]
  linear_combination t

theorem coeff_cov (i x y : Fin N) :
    star (coeff i x) * coeff i y =
      (N:ℂ)⁻¹ * wave (angle i * ((y.val:ℝ) - x.val)) := by
  have h : coeff i x * wave (angle i * ((y.val:ℝ) - x.val)) = coeff i y := by
    rw [coeff,coeff,div_mul_eq_mul_div,← wave_add]
    congr 2
    ring
  rw [← h,← mul_assoc,coeff_norm]

theorem site_cov (n : Fin N → ℝ) (x y : Fin N) :
    ev (density n) (star (site ann x) * site ann y) =
      (N:ℂ)⁻¹ * ∑ i, (n i:ℂ) * wave (angle i * ((y.val:ℝ) - x.val)) := by
  rw [site,site,star_sum,sum_mul,ev_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,ev_sum,sum_eq_single i]
  · rw [star_smul,smul_mul_assoc,mul_smul_comm,ev_smul,ev_smul,occupation,
      ← mul_assoc,coeff_cov]
    ring
  · intro j _ hj
    rw [star_smul,smul_mul_assoc,mul_smul_comm,ev_smul,ev_smul,mode_cov,if_neg hj,
      mul_zero,mul_zero]
  · simp

end PriceOfLocality.RingCAR
