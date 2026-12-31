import PriceOfLocality.FTrace
import PriceOfLocality.FJW
import Mathlib.Tactic.LinearCombination

/-! Product state in the occupation basis. The mode intertwiners
are valid also at occupation zero and one. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Matrix Finset
variable {N : ℕ}

def weight (n : Fin N → ℝ) (b : Config N) : ℝ :=
  ∏ i, if b i then n i else 1 - n i

def density (n : Fin N → ℝ) : Op N :=
  diagonal (fun b => (weight n b : ℂ))

theorem weight_sum (n : Fin N → ℝ) : ∑ b, weight n b = 1 := by
  have e := Fintype.prod_sum (κ := fun _ : Fin N => Bool)
    (fun i b => if b then n i else 1 - n i)
  simpa only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false,
    show ∀ a : ℝ, a+(1-a)=1 by intro a; ring, prod_const_one, weight] using e.symm

theorem trace_density (n : Fin N → ℝ) : trace (density n) = 1 := by
  rw [density, trace_diagonal, ← Complex.ofReal_sum, weight_sum, Complex.ofReal_one]

theorem weight_nonneg {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    (b : Config N) : 0 ≤ weight n b := by
  apply prod_nonneg
  intro i _
  split
  · exact (hn i).1
  · exact sub_nonneg.mpr (hn i).2

theorem weight_pos {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Ioo (0:ℝ) 1)
    (b : Config N) : 0 < weight n b := by
  apply prod_pos
  intro i _
  split
  · exact (hn i).1
  · exact sub_pos.mpr (hn i).2

theorem weight_pair (n : Fin N → ℝ) (i : Fin N) (b : Config N) (h : b i = false) :
    (1-n i) * weight n (flipAt i b) = n i * weight n b := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _
    (fun j => if b j then n j else 1 - n j) (mem_univ i)]
  have e : (∏ j ∈ univ.erase i, if flipAt i b j then n j else 1 - n j) =
      ∏ j ∈ univ.erase i, if b j then n j else 1 - n j := by
    apply prod_congr rfl
    intro j hj
    rw [flipAt_other (mem_erase.mp hj).1]
  simp [flipAt_self, h, e]
  ring

theorem block_shift (n : Fin N → ℝ) (i : Fin N) :
    (1-(n i:ℂ)) • (ann i * density n) = (n i:ℂ) • (density n * ann i) := by
  ext b c : 1
  rw [smul_apply, smul_apply, density, mul_diagonal, diagonal_mul, smul_eq_mul,
    smul_eq_mul, ann_apply]
  by_cases he : c = flipAt i b
  · subst c
    cases h : b i with
    | true => simp
    | false =>
      have he' := congrArg Complex.ofReal (weight_pair n i b h)
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] at he'
      simp only [if_true, Bool.false_eq_true, if_false]
      rw [mul_comm (jwSign i b), ← mul_assoc, he', mul_assoc]
  · simp [he]

theorem density_star (n : Fin N → ℝ) : star (density n) = density n := by
  ext b c : 1
  by_cases h : b = c
  · subst c
    simp [Matrix.star_apply,density]
  · simp [Matrix.star_apply,density,h,Ne.symm h]

theorem block_shift_star (n : Fin N → ℝ) (i : Fin N) :
    (n i:ℂ) • (star (ann i) * density n) = (1-(n i:ℂ)) • (density n * star (ann i)) := by
  simpa only [star_smul,Matrix.star_mul,star_sub,star_one,density_star,Complex.star_def,
    Complex.conj_ofReal] using congrArg star (block_shift n i).symm

theorem number_comm (n : Fin N → ℝ) (i : Fin N) :
    star (ann i) * ann i * density n = density n * (star (ann i) * ann i) := by
  simp only [ann_number,density,diagonal_mul_diagonal,mul_comm]

theorem occupation (n : Fin N → ℝ) (i : Fin N) :
    ev (density n) (star (ann i) * ann i) = (n i:ℂ) := by
  have t := ev_cycle (block_shift n i) (star (ann i))
  have e := ann_star_anti i i
  rw [if_pos rfl] at e
  rw [eq_sub_of_add_eq e, ev_sub, show ev (density n) 1 = 1 by simp [ev,trace_density]] at t
  linear_combination t

end PriceOfLocality.RingCAR
