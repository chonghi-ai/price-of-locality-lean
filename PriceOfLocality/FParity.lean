import PriceOfLocality.FProduct
import PriceOfLocality.FDFT

/-! Parity in the same occupation basis, without imposing homogeneity on jumps. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

def signAll (b : Config N) : ℂ := ∏ j, if b j then (-1:ℂ) else 1

theorem signAll_sq (b : Config N) : signAll b * signAll b = 1 := by
  unfold signAll
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  split <;> simp

theorem signAll_flip (i : Fin N) (b : Config N) : signAll (flipAt i b) = -signAll b := by
  unfold signAll
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => if b j then (-1:ℂ) else 1) (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, if flipAt i b j then (-1:ℂ) else 1) =
      ∏ j ∈ univ.erase i, if b j then (-1:ℂ) else 1 := by
    apply prod_congr rfl
    intro j hj
    rw [flipAt_other (mem_erase.mp hj).1]
  rw [e,flipAt_self]
  cases b i <;> simp

def parityOp (N : ℕ) : Op N := Matrix.diagonal signAll
def par (X : Op N) : Op N := parityOp N * X * parityOp N

theorem parity_sq (N : ℕ) : parityOp N * parityOp N = 1 := by
  simp only [parityOp,Matrix.diagonal_mul_diagonal,signAll_sq,Matrix.diagonal_one]

theorem parity_star (N : ℕ) : star (parityOp N) = parityOp N := by
  have hx (b : Config N) : star (signAll b) = signAll b := by
    unfold signAll
    rw [star_prod]
    apply prod_congr rfl
    intro i _
    split <;> simp
  ext b c : 1
  by_cases h : b = c
  · subst c
    rw [Matrix.star_apply, parityOp, Matrix.diagonal_apply_eq, hx]
  · simp [Matrix.star_apply,parityOp,h,Ne.symm h]

theorem par_par (X : Op N) : par (par X) = X := by
  unfold par
  rw [← mul_assoc, ← mul_assoc, parity_sq, one_mul, mul_assoc, parity_sq, mul_one]

theorem par_one (N : ℕ) : par (1 : Op N) = 1 := by simp [par,parity_sq]

theorem par_star (X : Op N) : par (star X) = star (par X) := by
  simp only [par,star_mul,parity_star,mul_assoc]

theorem par_mul (X Y : Op N) : par (X*Y) = par X * par Y := by
  unfold par
  simp only [mul_assoc]
  rw [← mul_assoc (parityOp N) (parityOp N),parity_sq,one_mul]

theorem par_add (X Y : Op N) : par (X+Y) = par X + par Y := by
  simp only [par,mul_add,add_mul]

theorem par_sub (X Y : Op N) : par (X-Y) = par X - par Y := by
  simp only [par,mul_sub,sub_mul]

theorem par_smul (z : ℂ) (X : Op N) : par (z • X) = z • par X := by
  simp only [par, Matrix.mul_smul, Matrix.smul_mul]

theorem par_diag (d : Config N → ℂ) : par (Matrix.diagonal d) = Matrix.diagonal d := by
  have e : parityOp N * Matrix.diagonal d = Matrix.diagonal d * parityOp N := by
    simp only [parityOp,Matrix.diagonal_mul_diagonal,mul_comm]
  rw [par,e,mul_assoc,parity_sq,mul_one]

theorem ev_par (n : Fin N → ℝ) (X : Op N) : ev (density n) (par X) = ev (density n) X := by
  have h : parityOp N * density n = density n * parityOp N := by
    simp only [parityOp,density,Matrix.diagonal_mul_diagonal,mul_comm]
  rw [par,ev_comm h,← mul_assoc,parity_sq,one_mul]

theorem par_ann (i : Fin N) : par (ann i) = -ann i := by
  ext b c : 1
  rw [par,parityOp, Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.neg_apply]
  by_cases he : c = flipAt i b
  · subst c
    rw [signAll_flip,mul_neg,mul_comm (signAll b),mul_assoc,signAll_sq,mul_one]
  · simp [ann_apply,he]

theorem par_cre (i : Fin N) : par (star (ann i)) = -star (ann i) := by
  rw [par_star,par_ann,star_neg]

theorem par_site (x : Fin N) : par (site ann x) = -site ann x := by
  unfold site
  simp only [par, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← par,par_ann,smul_neg]

end PriceOfLocality.RingCAR
