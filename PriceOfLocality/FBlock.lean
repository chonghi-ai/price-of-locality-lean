import PriceOfLocality.FProduct

/-! Equation (3.4) in the occupation basis. The two sectors retain
the same ordering of all of the other mode labels. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Matrix Finset
variable {N : ℕ}

/-- The product distribution on all modes except i. -/
def others (n : Fin N → ℝ) (i : Fin N) (b : Config N) : ℝ :=
  ∏ j ∈ univ.erase i, if b j then n j else 1 - n j

theorem others_flip (n : Fin N → ℝ) (i : Fin N) (b : Config N) :
    others n i (flipAt i b) = others n i b := by
  unfold others
  apply prod_congr rfl
  intro j hj
  rw [flipAt_other (mem_erase.mp hj).1]

theorem weight_others (n : Fin N → ℝ) (i : Fin N) (b : Config N) :
    weight n b = (if b i then n i else 1 - n i) * others n i b :=
  (mul_prod_erase _ (fun j => if b j then n j else 1 - n j) (mem_univ i)).symm

/-- All entries in each diagonal block. For empty inputs this is C* C,
and for occupied inputs it is minus B* B. -/
theorem adjD_block (L : Op N) (i : Fin N) {b d : Config N} (h : d i = b i) :
    adjD L (star (ann i) * ann i) b d =
      ∑ c, if c i = b i then 0 else
        if b i then -(star (L c b) * L c d) else star (L c b) * L c d := by
  rw [adjD, ann_number, Matrix.sub_apply, smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, h, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, sum_mul, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  cases b i <;> cases c i <;> simp <;> ring

/-- The weighted squared modulus of the off-diagonal block with
target sector t, equal to the expectation of C* C or B* B. -/
def blockGram (n : Fin N → ℝ) (i : Fin N) (L : Op N) (t : Bool) : ℝ :=
  ∑ b : Config N, ∑ c : Config N,
    if b i = !t ∧ c i = t then others n i b * ‖L c b‖^2 else 0

theorem rate_block (n : Fin N → ℝ) (i : Fin N) (L : Op N) :
    ev (density n) (adjD L (star (ann i) * ann i)) =
      (1 - (n i : ℂ)) * (blockGram n i L true : ℂ) -
      (n i : ℂ) * (blockGram n i L false : ℂ) := by
  simp only [ev, trace, diag_apply, density, diagonal_mul, adjD_block L i rfl,
    weight_others n i, blockGram, Complex.ofReal_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have hs : star (L c b) * L c b = ((‖L c b‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hs]
  cases b i <;> cases c i <;> simp <;> ring

end PriceOfLocality.RingCAR
