import PriceOfLocality.P6Factors
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

def modePiece (i : Fin N) (e l g : ℝ) (A : Op N) :=
  (Complex.I * (e:ℂ)) • (star (ann i) * ann i * A - A * (star (ann i) * ann i)) +
  (l:ℂ) • adjD (ann i) A + (g:ℂ) • adjD (star (ann i)) A

def digit (b : Bool) : ℂ := if b then 1 else 0

def stepEntry (e l g : ℝ) (b c : Bool) (x y : ℂ) : ℂ :=
  Complex.I * e * ((digit b - digit c) * x) +
  l * (digit b * digit c * y - (digit b + digit c)*x/2) +
  g * ((1-digit b) * (1-digit c) * y - (2-digit b-digit c)*x/2)

theorem modePiece_apply (i : Fin N) (e l g : ℝ) (A : Op N) (b c : Config N) :
    modePiece i e l g A b c = stepEntry e l g (b i) (c i) (A b c)
      (jwSign i b * jwSign i c * A (flipAt i b) (flipAt i c)) := by
  simp only [modePiece,adjD,star_star,ann_number,ann_hole, Matrix.add_apply,Matrix.smul_apply,
    Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_ann_apply,
    mul_ann_star_apply,ann_mul_apply,ann_star_mul_apply,smul_eq_mul,stepEntry,digit]
  cases b i <;> cases c i <;> simp <;> ring_nf; simp

def eigenTerm (e l g : ℝ) (z : Bool × Bool) : ℂ :=
  if z.1 = z.2 then (if z.1 then -((l:ℂ)+g) else 0)
  else -((l:ℂ)+g)/2 + (if z.1 then Complex.I*e else -(Complex.I*e))

theorem step_factor (e l g n : ℝ) (hb : (l:ℂ)*n = g*(1-(n:ℂ))) (b c : Bool)
    (z : Bool × Bool) (r : ℂ) :
    stepEntry e l g b c (r * factor n z (b,c)) (r * factor n z (!b,!c)) =
      eigenTerm e l g z * (r * factor n z (b,c)) := by
  rcases z with ⟨_|_,_|_⟩ <;> cases b <;> cases c <;>
    simp [stepEntry,digit,eigenTerm,factor] <;> ring_nf <;>
    linear_combination -r * hb

end PriceOfLocality.RingCAR
