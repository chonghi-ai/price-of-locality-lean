import PriceOfLocality.Q6Span
import PriceOfLocality.Q6Diff

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain
def jets (P : Op k → Prop) : ℕ → Op k → Prop
  | 0,X => P X
  | n+1,X => P X ∧ ∀ c i, jets P n (grad (mode c i) X)

theorem grad_add (a X Y : Op k) : grad a (X+Y) = grad a X + grad a Y := by
  simp only [grad,RingCAR.deriv,mul_add,par_add,add_mul]
  abel

theorem grad_smul (a X : Op k) (z : ℂ) : grad a (z • X) = z • grad a X := by
  simp only [grad,RingCAR.deriv,par_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem wick_induction (P : Op k → Prop) (hone : P 1) (hadd : ∀ X Y, P X → P Y → P (X+Y))
    (hsm : ∀ (z : ℂ) X, P X → P (z • X))
    (hl : ∀ c i X, P X → (∀ d j, P (grad (mode d j) X)) → P (mode c i * X))
    (X : Op k) : P X := by
  have add (n : ℕ) (Y Z : Op k) (hY : jets P n Y) (hZ : jets P n Z) : jets P n (Y+Z) := by
    induction n generalizing Y Z with
    | zero => exact hadd _ _ hY hZ
    | succ n ih =>
      rw [jets] at *
      refine ⟨hadd _ _ hY.1 hZ.1,fun c i => ?_⟩
      rw [grad_add]
      exact ih _ _ (hY.2 c i) (hZ.2 c i)
  have sm (z : ℂ) (n : ℕ) (Y : Op k) (hY : jets P n Y) : jets P n (z • Y) := by
    induction n generalizing Y with
    | zero => exact hsm _ _ hY
    | succ n ih =>
      rw [jets] at *
      refine ⟨hsm _ _ hY.1,fun c i => ?_⟩
      rw [grad_smul]
      exact ih _ (hY.2 c i)
  have mul (c : Bool) (i : Fin k) (Y : Op k) (hY : ∀ n, jets P n Y) (n : ℕ) :
      jets P n (mode c i * Y) := by
    have claim (Z : Op k) (hZ : ∀ n, jets P n Z) : P (mode c i * Z) :=
      hl _ _ _ (hZ 0) (by have := hZ 1; rw [jets] at this; exact this.2)
    induction n generalizing Y with
    | zero => exact claim Y hY
    | succ n ih =>
      rw [jets]
      refine ⟨claim Y hY,fun d j => ?_⟩
      rw [grad_left (par_mode c i) (anti_coeff d c j i),sub_eq_add_neg,← neg_one_smul ℂ
        (mode c i * _)]
      exact add n _ _ (sm _ n Y (hY n)) (sm _ n _ (ih _ fun m => by
        have hh := hY (m+1)
        rw [jets] at hh
        exact hh.2 d j))
  have one (n : ℕ) : jets P n 1 := by
    induction n with
    | zero => exact hone
    | succ n ih =>
      rw [jets]
      refine ⟨hone,fun c i => ?_⟩
      simpa [grad,RingCAR.deriv,par_one] using sm 0 n _ ih
  exact left_induct (fun Y => ∀ n, jets P n Y) one
    (fun Y Z a b n => add n Y Z (a n) (b n))
    (fun z Y a n => sm z n Y (a n)) mul X 0

theorem diff_add (H : Mat k) (X Y : Op k) : diff H (X+Y) = diff H X + diff H Y := by
  simp only [diff,grad_add,smul_add,sum_add_distrib]

theorem diff_smul (H : Mat k) (X : Op k) (z : ℂ) : diff H (z • X) = z • diff H X := by
  simp only [diff,grad_smul,Finset.smul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

theorem diff_one (H : Mat k) : diff H 1 = 0 := by simp [diff,grad,RingCAR.deriv,par_one,show par (0:Op k) = 0 by simp [par]]

end PriceOfLocality.Marginal
