import PriceOfLocality.FTrigBase

/-! Normalization for either sign of the Fourier phase. -/
noncomputable section
namespace PriceOfLocality.RingCAR
variable {N : ℕ}

theorem square_smul (ρ X : Op N) (z : ℂ) :
    square ρ (z • X) = ((star z * z) * ev ρ (star X * X)).re := by
  rw [square, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ev_smul]

theorem square_normalized [NeZero N] (ρ X : Op N) {z : ℂ}
    (h : star z * z = (N : ℂ)⁻¹) :
    (N:ℝ) * square ρ (z • X) = square ρ X := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [square_smul, h, square]
  have he (x : ℂ) : (N : ℝ) * x.re = ((N:ℂ) * x).re := by simp [Complex.mul_re]
  rw [he, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem square_coeff [NeZero N] (ρ X : Op N) (i x : Fin N) :
    (N:ℝ) * square ρ (coeff i x • X) = square ρ X :=
  square_normalized ρ X (coeff_norm i x)

theorem square_coeff_star [NeZero N] (ρ X : Op N) (i x : Fin N) :
    (N:ℝ) * square ρ (star (coeff i x) • X) = square ρ X :=
  square_normalized ρ X (by rw [star_star, mul_comm, coeff_norm])

end PriceOfLocality.RingCAR
