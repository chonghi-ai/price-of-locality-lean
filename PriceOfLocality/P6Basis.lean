import PriceOfLocality.P6Factors

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ} (n : Fin N → ℝ)

theorem coord_basis (z y : Code N) :
    coord n z (modeVec n y) = if z = y then 1 else 0 := by
  trans ∏ i, ∑ x, dualFactor (n i) (z i) x * factor (n i) (y i) x
  · rw [coord,Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    rw [modeDual,modeVec,Matrix.of_apply,mul_mul_mul_comm,twist_inv,one_mul,prod_mul_distrib]
    rfl
  · simp only [dual_left,prod_boole,mem_univ,forall_const,← funext_iff]

theorem basis_coord (x y : Code N) :
    ∑ z, modeVec n z (bra x) (ket x) * modeDual n z y = if x = y then 1 else 0 := by
  trans jwTwist (bra x) (ket x) * jwTwist (bra y) (ket y) *
    ∏ i, ∑ z, factor (n i) z (x i) * dualFactor (n i) z (y i)
  · rw [Fintype.prod_sum,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [modeDual,modeVec,Matrix.of_apply,mul_mul_mul_comm,prod_mul_distrib]
    rfl
  · simp only [dual_right,prod_boole,mem_univ,forall_const,← funext_iff]
    split
    · subst y; rw [twist_inv,one_mul]
    · rw [mul_zero]

theorem mode_expansion (X : Op N) :
    ∑ z, coord n z X • modeVec n z = X := by
  ext b c
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,coord,sum_mul]
  rw [sum_comm]
  let x := codeOf b c
  change (∑ y, ∑ z, modeDual n z y * X (bra y) (ket y) * modeVec n z (bra x) (ket x)) = _
  simp only [mul_comm (_ * X _ _) (modeVec _ _ _ _),← mul_assoc, ← sum_mul,basis_coord]
  simp
  rfl

theorem modeVec_ne_zero (z : Code N) : modeVec n z ≠ 0 := by
  intro he
  have hh := coord_basis n z z
  simp [he,coord] at hh

def emptyCode (N : ℕ) : Code N := fun _ => (false,false)

theorem modeVec_empty : modeVec n (emptyCode N) = 1 := by
  ext b c
  simp only [modeVec,Matrix.of_apply,emptyCode,factor,ite_true,Bool.false_eq_true,ite_false,
    prod_boole,mem_univ,forall_const,← funext_iff,Matrix.one_apply]
  split
  · subst c
    simp [jwTwist,jwSign_mul]
  · simp

end PriceOfLocality.RingCAR
