import PriceOfLocality.Q6Rotate

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain
def size (u : Fin k → ℂ) : ℝ := ∑ i, Complex.normSq (u i)
def form (C : Mat k) (u : Fin k → ℂ) : ℝ := (∑ i, ∑ j, star (u i) * u j * C i j).re
def admissible (C : Mat k) := C.IsHermitian ∧ ∀ u, form C u ∈ Set.Icc (0:ℝ) (size u)

def con (C : Mat k) (c : Bool) (i j : Fin k) : ℂ :=
  if c then C i j else (if i = j then 1 else 0) - C j i

def gaussian (C : Mat k) (ρ : Op k) := valid ρ ∧ ∀ c i (X : Op k),
  ev ρ (mode c i * X) =
    ∑ j, con C c i j * ev ρ (RingCAR.deriv (mode c j) X)

theorem col_size (U : Uni k) (j : Fin k) : size (fun i => U.val i j) = 1 := by
  apply Complex.ofReal_injective
  rw [size,Complex.ofReal_sum]
  simp only [Complex.normSq_eq_conj_mul_self,← Complex.star_def,ortho,if_true,
    Complex.ofReal_one]

theorem form_eigen {C : Mat k} (h : C.IsHermitian) (j : Fin k) :
    form C (fun i => h.eigenvectorUnitary.val i j) = h.eigenvalues j := by
  rw [h.eigenvalues_eq j,form]
  simp only [IsHermitian.eigenvectorUnitary_apply,dotProduct,Pi.star_apply,mulVec,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro l _
  ring

theorem diag_expansion {C : Mat k} (h : C.IsHermitian) (i j : Fin k) :
    C i j = ∑ r, h.eigenvectorUnitary.val i r * (h.eigenvalues r:ℂ) *
      star (h.eigenvectorUnitary.val j r) := by
  have eq := congrArg (fun A : Mat k => A i j) h.spectral_theorem
  simpa only [Unitary.conjStarAlgAut_apply,mul_apply,diagonal_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
    Function.comp_apply,Matrix.star_apply,RCLike.ofReal_eq_complex_ofReal] using eq

def phaseU (U : Uni k) (c : Bool) (i r : Fin k) : ℂ :=
  if c then U.val i r else star (U.val i r)

def occU (n : Fin k → ℝ) (c : Bool) (r : Fin k) : ℂ :=
  if c then n r else 1 - (n r:ℂ)

def rotMode (U : Uni k) (c : Bool) (r : Fin k) :=
  if c then star (rot U r) else rot U r

theorem con_expansion {C : Mat k} (h : C.IsHermitian) (c : Bool) (i j : Fin k) :
    con C c i j = ∑ r, phaseU h.eigenvectorUnitary c i r * occU h.eigenvalues c r *
      star (phaseU h.eigenvectorUnitary c j r) := by
  cases c
  · simp only [con,Bool.false_eq_true,ite_false,phaseU,occU,star_star]
    rw [diag_expansion h j i, show (if i = j then (1:ℂ) else 0) =
        ∑ r, h.eigenvectorUnitary.val j r * star (h.eigenvectorUnitary.val i r) by
      simp only [complete,eq_comm],← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · exact diag_expansion h i j

theorem rotMode_expand (U : Uni k) (c : Bool) (r : Fin k) :
    rotMode U c r = ∑ j, star (phaseU U c j r) • mode c j := by
  cases c <;> simp only [rotMode,rot,packet,mode,phaseU,star_sum,star_smul,
    Bool.false_eq_true,ite_false,ite_true,star_star]

theorem mode_expand (U : Uni k) (c : Bool) (i : Fin k) :
    mode c i = ∑ r, phaseU U c i r • rotMode U c r := by
  cases c
  · exact (inv_rot U i).symm
  · simpa only [star_sum,star_smul,star_star] using congrArg star (inv_rot U i).symm

theorem deriv_sum (c : Bool) (U : Uni k) (r : Fin k) (X : Op k) :
    RingCAR.deriv (rotMode U c r) X =
      ∑ j, star (phaseU U c j r) • RingCAR.deriv (mode c j) X := by
  simp only [rotMode_expand,RingCAR.deriv,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,← sum_sub_distrib,smul_sub]

end PriceOfLocality.Marginal
