import PriceOfLocality.Q6Cov

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain
abbrev grad (a X : Op k) := RingCAR.deriv a X
def diff (H : Mat k) (X : Op k) :=
  ∑ i, ∑ j, H i j • grad (star (ann j)) (grad (ann i) X)

theorem grad_left {a b : Op k} {z : ℂ} (hb : par b = -b)
    (h : a*b + b*a = z • (1 : Op k)) (X : Op k) :
    grad a (b*X) = z • X - b * grad a X := by
  rw [grad,grad,RingCAR.deriv,RingCAR.deriv,par_mul,hb,neg_mul,neg_mul,
    ← mul_assoc,eq_sub_of_add_eq h,sub_mul,Matrix.smul_mul,one_mul]
  noncomm_ring

theorem grad_grad {a b : Op k} {z : ℂ} (ha : par a = -a) (hb : par b = -b)
    (h : a*b + b*a = z • (1 : Op k)) (X : Op k) :
    grad a (grad b X) = -grad b (grad a X) := by
  unfold grad RingCAR.deriv
  rw [par_sub,par_sub,par_mul,par_mul,par_mul,par_mul,ha,hb,par_par]
  have e : (a*b+b*a)*X - X*(a*b+b*a) = 0 := by
    rw [h,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,sub_self]
  linear_combination (norm := noncomm_ring) e

theorem double_left {a b y : Op k} {u v : ℂ} (hy : par y = -y)
    (ha : a*y + y*a = u • (1 : Op k)) (hb : b*y + y*b = v • (1 : Op k)) (X : Op k) :
    grad b (grad a (y*X)) =
      u • grad b X - v • grad a X + y * grad b (grad a X) := by
  rw [grad_left hy ha]
  have e (A B : Op k) : grad b (u • A - B) = u • grad b A - grad b B := by
    simp only [grad,RingCAR.deriv,par_sub,par_smul,mul_sub,sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,smul_sub]
    abel
  rw [e,grad_left hy hb]
  abel

theorem double_comm {a b y : Op k} {u v : ℂ} (hy : par y = -y)
    (ha : par a = -a) (hb : par b = -b) (ha' : a*y + y*a = u • (1 : Op k))
    (hb' : b*y + y*b = v • (1 : Op k)) (X : Op k) :
    grad b (grad a (grad y X)) = grad y (grad b (grad a X)) := by
  rw [grad_grad ha hy ha',show ∀ Z, grad b (-Z) = -grad b Z by
    intro Z; simp [grad,RingCAR.deriv,par]; abel,grad_grad hb hy hb',neg_neg]

def pairCoeff (c d : Bool) (i j : Fin k) : ℂ := if d ≠ c ∧ i = j then 1 else 0

theorem anti_coeff (c d : Bool) (i j : Fin k) :
    mode c i * mode d j + mode d j * mode c i = pairCoeff c d i j • (1 : Op k) := by
  rw [mode_anti,pairCoeff]
  split <;> simp

theorem diff_comm (H : Mat k) (c : Bool) (l : Fin k) (X : Op k) :
    diff H (grad (mode c l) X) = grad (mode c l) (diff H X) := by
  have eq (i j : Fin k) := double_comm (par_mode c l) (par_mode false i) (par_mode true j)
    (anti_coeff false c i l) (anti_coeff true c j l) X
  change ∑ i, ∑ j, H i j • grad (mode true j) (grad (mode false i) (grad (mode c l) X)) = _
  simp_rw [eq]
  simp only [grad,diff,RingCAR.deriv,par,Finset.mul_sum,Finset.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,← sum_sub_distrib,← smul_sub,mode,Bool.false_eq_true,
    ite_false,ite_true]

def slope (H : Mat k) (c : Bool) (i j : Fin k) := if c then H i j else -H j i

theorem diff_left (H : Mat k) (c : Bool) (l : Fin k) (X : Op k) :
    diff H (mode c l * X) = (∑ j, slope H c l j • grad (mode c j) X) +
      mode c l * diff H X := by
  have eq (i j : Fin k) := double_left (par_mode c l) (anti_coeff false c i l)
    (anti_coeff true c j l) X
  change ∑ i, ∑ j, H i j • grad (mode true j) (grad (mode false i) (mode c l * X)) = _
  simp_rw [eq,smul_add,smul_sub,sum_add_distrib,sum_sub_distrib,← Matrix.mul_smul,
    ← Finset.mul_sum]
  cases c <;> simp [mode,slope,pairCoeff,diff,ite_smul,smul_ite,Finset.sum_neg_distrib]


end PriceOfLocality.Marginal
