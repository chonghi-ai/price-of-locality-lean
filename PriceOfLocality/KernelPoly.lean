import PriceOfLocality.Batch04

/-! The Chebyshev kernel in Lemma 6.6. Polynomial division removes the origin. -/
noncomputable section
namespace PriceOfLocality
open Polynomial Real

def scaleKernel (J : ℕ) : Polynomial ℝ :=
  (C (J : ℝ)⁻¹ * (Chebyshev.T ℝ J).divX) ^ 2

variable {J : ℕ}

theorem kernel_index_pos (hJ : Odd J) : 0 < (J : ℝ) := by
  obtain ⟨k, rfl⟩ := hJ
  positivity

theorem scaleKernel_degree (hJ : Odd J) : (scaleKernel J).natDegree = 2*J-2 := by
  rw [scaleKernel, natDegree_pow, natDegree_C_mul (inv_ne_zero (kernel_index_pos hJ).ne'),
    natDegree_divX_eq_natDegree_tsub_one, Chebyshev.natDegree_T, Int.natAbs_natCast]
  omega

theorem scaleKernel_zero (hJ : Odd J) : (scaleKernel J).eval 0 = 1 := by
  have h : Even ((J : ℤ) - 1) := by
    obtain ⟨k, rfl⟩ := hJ
    exact ⟨k, by push_cast; ring⟩
  have hd (p : Polynomial ℝ) : p.divX.eval 0 = (derivative p).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_divX, coeff_derivative]
    simp
  have hu : ∀ z : ℤ, ((z.negOnePow : ℤ) : ℝ) ^ 2 = 1 := by
    intro z
    rcases Int.even_or_odd z with he | ho
    · simp [Int.negOnePow_even _ he]
    · simp [Int.negOnePow_odd _ ho]
  rw [scaleKernel, eval_pow, eval_mul, eval_C, hd, Chebyshev.T_derivative_eq_U, eval_mul,
    eval_intCast, Int.cast_natCast, Chebyshev.U_eval_zero_of_even _ h, ← mul_assoc,
    inv_mul_cancel₀ (kernel_index_pos hJ).ne', one_mul, hu]

theorem scaleKernel_eval (hJ : Odd J) {u : ℝ} (hu : u ≠ 0) :
    (scaleKernel J).eval u = ((Chebyshev.T ℝ J).eval u / (J*u)) ^ 2 := by
  have hi : Odd (J : ℤ) := by
    obtain ⟨k, rfl⟩ := hJ
    exact ⟨k, by push_cast; rfl⟩
  have h := divX_mul_X_add (Chebyshev.T ℝ J)
  rw [coeff_zero_eq_eval_zero, Chebyshev.T_eval_zero_of_odd _ hi, map_zero, add_zero] at h
  have h' := congrArg (Polynomial.eval u) h
  rw [eval_mul, eval_X] at h'
  rw [scaleKernel, eval_pow, eval_mul, eval_C, ← h']
  have hp := kernel_index_pos hJ
  field_simp

theorem scaleKernel_even (hJ : Odd J) (u : ℝ) :
    (scaleKernel J).eval (-u) = (scaleKernel J).eval u := by
  by_cases hu : u = 0
  · rw [hu, neg_zero]
  have hi : Odd (J : ℤ) := by
    obtain ⟨k,rfl⟩ := hJ
    exact ⟨k, by push_cast; rfl⟩
  rw [scaleKernel_eval hJ (neg_ne_zero.mpr hu), scaleKernel_eval hJ hu, Chebyshev.T_eval_neg,
    Int.negOnePow_odd _ hi]
  simp

theorem scaleKernel_nonneg (_hJ : Odd J) (u : ℝ) : 0 ≤ (scaleKernel J).eval u := by
  rw [scaleKernel, eval_pow]
  exact sq_nonneg _

theorem kernel_chebyshev_sin_sq (hJ : Odd J) (x : ℝ) :
    ((Chebyshev.T ℝ J).eval (sin x))^2 = sin (J*x)^2 := by
  rw [← cos_pi_div_two_sub, Chebyshev.T_real_cos, Int.cast_natCast,
    show (J : ℝ) * (π/2 - x) = π/2 - J*x + (↑(J/2) : ℝ)*π by
      obtain ⟨k,rfl⟩ := hJ
      rw [show (2*k+1)/2 = k by omega]
      push_cast
      ring, cos_add_nat_mul_pi, cos_pi_div_two_sub, mul_pow, ← pow_mul, Nat.mul_comm (J/2) 2, pow_mul]
  norm_num

end PriceOfLocality
