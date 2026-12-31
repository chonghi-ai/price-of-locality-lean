import PriceOfLocality.P6Station
import PriceOfLocality.FParity

/-! The two equal labels give 1 and the centered occupation. Unequal
labels record one of the two off-diagonal orientations. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}
abbrev Code (N : ℕ) := Fin N → Bool × Bool

def factor (n : ℝ) (z x : Bool × Bool) : ℂ :=
  if z.1 = z.2 then
    if x.1 = x.2 then (if z.1 then (if x.1 then 1 else 0) - (n:ℂ) else 1) else 0
  else if x = z then 1 else 0

def dualFactor (n : ℝ) (z x : Bool × Bool) : ℂ :=
  if z.1 = z.2 then
    if x.1 = x.2 then
      if z.1 then (if x.1 then 1 else -1) else (if x.1 then (n:ℂ) else 1-(n:ℂ))
    else 0
  else if x = z then 1 else 0

theorem dual_left (n : ℝ) (z y : Bool × Bool) :
    ∑ x, dualFactor n z x * factor n y x = if z = y then 1 else 0 := by
  rcases z with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
    simp [Fintype.sum_prod_type,dualFactor,factor]; ring

theorem dual_right (n : ℝ) (x y : Bool × Bool) :
    ∑ z, factor n z x * dualFactor n z y = if x = y then 1 else 0 := by
  rcases x with ⟨_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_⟩ <;>
    simp [Fintype.sum_prod_type,dualFactor,factor]

def jwTwist (b c : Config N) : ℂ :=
  ∏ j, if b j then jwSign j b * jwSign j c else 1

theorem twist_inv (b c : Config N) : jwTwist b c * jwTwist b c = 1 := by
  rw [jwTwist,← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  split
  · rw [mul_mul_mul_comm,jwSign_mul,jwSign_mul,one_mul]
  · exact one_mul _

theorem twist_flip (i : Fin N) (b c : Config N) :
    jwSign i b * jwSign i c * jwTwist (flipAt i b) (flipAt i c) = jwTwist b c := by
  unfold jwTwist
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => if b j then jwSign j b * jwSign j c else 1) (mem_univ i),← mul_assoc]
  congr 1
  · rw [flipAt_self,jwSign_same,jwSign_same]
    cases b i <;> simp [mul_mul_mul_comm (jwSign i b) (jwSign i c) (jwSign i b),jwSign_mul]
  · apply prod_congr rfl
    intro j hj
    rw [flipAt_other (mem_erase.mp hj).1,jwSign_flip,jwSign_flip]
    split_ifs <;> simp

def codeOf (b c : Config N) : Code N := fun i => (b i,c i)
def bra (x : Code N) : Config N := fun i => (x i).1
def ket (x : Code N) : Config N := fun i => (x i).2

def modeVec (n : Fin N → ℝ) (z : Code N) : Op N :=
  Matrix.of fun b c => jwTwist b c * ∏ i, factor (n i) (z i) (b i,c i)

def modeDual (n : Fin N → ℝ) (z x : Code N) : ℂ :=
  jwTwist (bra x) (ket x) * ∏ i, dualFactor (n i) (z i) (x i)

def coord (n : Fin N → ℝ) (z : Code N) (X : Op N) : ℂ :=
  ∑ x, modeDual n z x * X (bra x) (ket x)

end PriceOfLocality.RingCAR
