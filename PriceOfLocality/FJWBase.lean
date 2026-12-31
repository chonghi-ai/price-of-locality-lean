import PriceOfLocality.FBase

/-! Occupation basis in increasing mode order. The sign counts occupied
modes strictly before the bit that is changed. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset

variable {N : ℕ}

def flipAt (i : Fin N) (b : Config N) : Config N :=
  Function.update b i (!(b i))

theorem flipAt_self (i : Fin N) (b : Config N) : flipAt i b i = !(b i) :=
  Function.update_self _ _ _

theorem flipAt_other {i j : Fin N} (h : j ≠ i) (b : Config N) : flipAt i b j = b j :=
  Function.update_of_ne h _ _

theorem flipAt_flipAt (i : Fin N) (b : Config N) : flipAt i (flipAt i b) = b := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [flipAt_self,flipAt_self,Bool.not_not]
  · rw [flipAt_other hj,flipAt_other hj]

theorem flipAt_comm {i j : Fin N} (h : i ≠ j) (b : Config N) :
    flipAt i (flipAt j b) = flipAt j (flipAt i b) := by
  unfold flipAt
  rw [Function.update_of_ne h, Function.update_of_ne h.symm, Function.update_comm h.symm]

theorem flipAt_iff (i : Fin N) (b c : Config N) :
    b = flipAt i c ↔ c = flipAt i b := by
  constructor
  · rintro rfl
    rw [flipAt_flipAt]
  · rintro rfl
    rw [flipAt_flipAt]

def jwSign (i : Fin N) (b : Config N) : ℂ :=
  ∏ j : Fin N, if j < i ∧ b j = true then (-1:ℂ) else 1

theorem jwSign_mul (i : Fin N) (b : Config N) : jwSign i b * jwSign i b = 1 := by
  unfold jwSign
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  split <;> simp

theorem jwSign_ne (i : Fin N) (b : Config N) : jwSign i b ≠ 0 :=
  fun h => by simpa [h] using jwSign_mul i b

theorem jwSign_star (i : Fin N) (b : Config N) : star (jwSign i b) = jwSign i b := by
  unfold jwSign
  rw [star_prod]
  apply prod_congr rfl
  intro j _
  split <;> simp

theorem jwSign_flip (i j : Fin N) (b : Config N) :
    jwSign i (flipAt j b) = if j < i then -jwSign i b else jwSign i b := by
  unfold jwSign
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _
    (fun k => if k < i ∧ b k = true then (-1:ℂ) else 1) (mem_univ j)]
  have e : (∏ k ∈ univ.erase j, if k < i ∧ flipAt j b k = true then (-1:ℂ) else 1) =
      ∏ k ∈ univ.erase j, if k < i ∧ b k = true then (-1:ℂ) else 1 := by
    apply prod_congr rfl
    intro k hk
    rw [flipAt_other (mem_erase.mp hk).1]
  rw [e,flipAt_self]
  by_cases hj : j < i <;> cases hb : b j <;> simp [hj]

theorem jwSign_same (i : Fin N) (b : Config N) : jwSign i (flipAt i b) = jwSign i b := by
  rw [jwSign_flip,if_neg (lt_irrefl i)]

def ann (i : Fin N) : Op N :=
  Matrix.of fun b c => if c = flipAt i b then (if b i then 0 else jwSign i b) else 0

theorem ann_apply (i : Fin N) (b c : Config N) :
    ann i b c = if c = flipAt i b then (if b i then 0 else jwSign i b) else 0 := rfl

theorem ann_star_apply (i : Fin N) (b c : Config N) :
    star (ann i) b c = if c = flipAt i b then (if b i then jwSign i b else 0) else 0 := by
  rw [Matrix.star_apply,ann_apply]
  simp only [flipAt_iff i b c]
  by_cases he : c = flipAt i b
  · subst c
    rw [if_pos rfl,if_pos rfl,flipAt_self,jwSign_same]
    cases b i <;> simp [jwSign_star]
  · rw [if_neg he,if_neg he,star_zero]

end PriceOfLocality.RingCAR
