import PriceOfLocality.FJWBase

/-! The full CAR in the finite occupation basis. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset

variable {N : ℕ}

theorem ann_mul_apply (i : Fin N) (A : Op N) (b c : Config N) :
    (ann i * A) b c = (if b i then 0 else jwSign i b) * A (flipAt i b) c := by
  rw [Matrix.mul_apply,sum_eq_single (flipAt i b),ann_apply,if_pos rfl]
  · intro d _ hd
    rw [ann_apply,if_neg hd,zero_mul]
  · simp

theorem ann_star_mul_apply (i : Fin N) (A : Op N) (b c : Config N) :
    (star (ann i) * A) b c = (if b i then jwSign i b else 0) * A (flipAt i b) c := by
  rw [Matrix.mul_apply,sum_eq_single (flipAt i b),ann_star_apply,if_pos rfl]
  · intro d _ hd
    rw [ann_star_apply,if_neg hd,zero_mul]
  · simp

theorem mul_ann_apply (i : Fin N) (A : Op N) (b c : Config N) :
    (A * ann i) b c = A b (flipAt i c) * (if c i then jwSign i c else 0) := by
  rw [Matrix.mul_apply,sum_eq_single (flipAt i c),ann_apply,flipAt_flipAt,if_pos rfl,
    flipAt_self,jwSign_same]
  · cases c i <;> simp
  · intro d _ hd
    rw [ann_apply,if_neg (mt (flipAt_iff i c d).mp hd),mul_zero]
  · simp

theorem mul_ann_star_apply (i : Fin N) (A : Op N) (b c : Config N) :
    (A * star (ann i)) b c = A b (flipAt i c) * (if c i then 0 else jwSign i c) := by
  rw [Matrix.mul_apply,sum_eq_single (flipAt i c),ann_star_apply,flipAt_flipAt,if_pos rfl,
    flipAt_self,jwSign_same]
  · cases c i <;> simp
  · intro d _ hd
    rw [ann_star_apply,if_neg (mt (flipAt_iff i c d).mp hd),mul_zero]
  · simp

theorem ann_number (i : Fin N) :
    star (ann i) * ann i = Matrix.diagonal (fun b : Config N => if b i then (1:ℂ) else 0) := by
  ext b c
  rw [ann_star_mul_apply,ann_apply,flipAt_self,flipAt_flipAt,jwSign_same,Matrix.diagonal_apply]
  by_cases h : c = b
  · subst c
    cases b i <;> simp [jwSign_mul]
  · simp [h,Ne.symm h]

theorem ann_hole (i : Fin N) :
    ann i * star (ann i) = Matrix.diagonal (fun b : Config N => if b i then (0:ℂ) else 1) := by
  ext b c
  rw [ann_mul_apply,ann_star_apply,flipAt_self,flipAt_flipAt,jwSign_same,Matrix.diagonal_apply]
  by_cases h : c = b
  · subst c
    cases b i <;> simp [jwSign_mul]
  · simp [h,Ne.symm h]

theorem jwSign_anticomm {i j : Fin N} (h : i ≠ j) (b : Config N) :
    jwSign i b * jwSign j (flipAt i b) + jwSign j b * jwSign i (flipAt j b) = 0 := by
  rw [jwSign_flip,jwSign_flip]
  rcases lt_or_gt_of_ne h with hl|hl
  · rw [if_pos hl,if_neg (not_lt.mpr hl.le),mul_neg,mul_comm (jwSign j b),neg_add_cancel]
  · rw [if_neg (not_lt.mpr hl.le),if_pos hl,mul_neg,mul_comm (jwSign j b),add_neg_cancel]

theorem ann_anti (i j : Fin N) : ann i * ann j + ann j * ann i = 0 := by
  ext b c
  rw [Matrix.add_apply,ann_mul_apply,ann_mul_apply,ann_apply,ann_apply,Matrix.zero_apply]
  by_cases h : i = j
  · subst j
    rw [flipAt_self]
    cases b i <;> simp
  rw [flipAt_other h,flipAt_other (Ne.symm h),flipAt_comm h]
  by_cases he : c = flipAt j (flipAt i b)
  · rw [if_pos he,if_pos he]
    cases b i <;> cases b j <;> simp [jwSign_anticomm h]
  · simp [he]

theorem ann_star_anti (i j : Fin N) :
    ann i * star (ann j) + star (ann j) * ann i = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,ann_hole,ann_number]
    ext b c
    rw [Matrix.add_apply,Matrix.diagonal_apply,Matrix.diagonal_apply,Matrix.one_apply]
    cases b i <;> simp
  rw [if_neg h]
  ext b c
  rw [Matrix.add_apply,ann_mul_apply,ann_star_mul_apply,ann_star_apply,ann_apply,Matrix.zero_apply]
  rw [flipAt_other h,flipAt_other (Ne.symm h),flipAt_comm h]
  by_cases he : c = flipAt j (flipAt i b)
  · rw [if_pos he,if_pos he]
    cases b i <;> cases b j <;> simp [jwSign_anticomm h]
  · simp [he]

end PriceOfLocality.RingCAR
