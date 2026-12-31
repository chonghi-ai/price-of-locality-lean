import PriceOfLocality.EllTheta

/-! Symmetric finite theta products with negative powers cleared. -/
noncomputable section
namespace PriceOfLocality.Ell
open Polynomial

def thetaPoly (q : ℝ) (M : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range M, (1 + C (q^(2*j+1)) * X) * (X + C (q^(2*j+1)))

theorem thetaPoly_step (q : ℝ) (M : ℕ) :
    thetaPoly q (M+1) =
      thetaPoly q M * ((1 + C (q^(2*M+1)) * X) * (X + C (q^(2*M+1)))) := by
  unfold thetaPoly
  rw [Finset.prod_range_succ]

theorem thetaLinear_degree (a : ℝ) : (1 + C a * X).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X.le))

theorem thetaPoly_degree (q : ℝ) (M : ℕ) : (thetaPoly q M).natDegree ≤ 2*M := by
  induction M with
  | zero => simp [thetaPoly]
  | succ M ih =>
    rw [thetaPoly_step, Nat.mul_succ]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      (natDegree_mul_le.trans (Nat.add_le_add (thetaLinear_degree _) (natDegree_X_add_C _).le)))

theorem thetaPoly_reflect (q : ℝ) (M : ℕ) :
    reflect (2*M) (thetaPoly q M) = thetaPoly q M := by
  have e (a : ℝ) :
      reflect 2 ((1 + C a * X) * (X + C a)) = (1 + C a * X) * (X + C a) := by
    have e0 : reflect 1 (1 : ℝ[X]) = X := by
      simp
    have e1 : reflect 1 (X : ℝ[X]) = 1 := by
      simp
    rw [reflect_mul _ _ (thetaLinear_degree a) (natDegree_X_add_C _).le,
      reflect_add,reflect_C_mul,e0,e1,reflect_add,e1,reflect_C,pow_one]
    ring
  induction M with
  | zero => simp [thetaPoly]
  | succ M ih =>
    rw [thetaPoly_step,Nat.mul_succ,
      reflect_mul _ _ (thetaPoly_degree _ _)
        (natDegree_mul_le.trans (Nat.add_le_add (thetaLinear_degree _) (natDegree_X_add_C _).le)),
      ih,e]

theorem thetaPoly_shift (q : ℝ) (M : ℕ) :
    (C q * X + C (q^(2*M))) * (thetaPoly q M).comp (C (q^2) * X) =
    C (q^(2*M)) * ((1 + C (q^(2*M+1)) * X) * thetaPoly q M) := by
  induction M with
  | zero => simp [thetaPoly, add_comm]
  | succ M ih =>
    rw [thetaPoly_step,mul_comp,mul_comp,add_comp,add_comp,mul_comp,X_comp,
      one_comp,C_comp]
    simp only [Nat.mul_succ,pow_add,pow_one,map_mul,map_pow] at *
    calc
      _ = ((C q * X + C q ^ (2*M)) * (thetaPoly q M).comp (C q ^ 2 * X)) *
          (C q ^ 2 * (1 + (C q ^ (2*M) * C q ^ 2 * C q) * X) *
          (X + C q ^ (2*M) * C q)) := by ring
      _ = _ := by rw [ih]; ring

theorem thetaCoeff_shift (f : ℝ[X]) (a : ℝ) (i : ℕ) :
    (f.comp (C a * X)).coeff i = a^i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h,mul_comm]
    · rw [mul_zero]

end PriceOfLocality.Ell
