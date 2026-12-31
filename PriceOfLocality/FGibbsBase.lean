import PriceOfLocality.FProduct
import PriceOfLocality.FDFT
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp

/-! Normalized exponential of the diagonal momentum Hamiltonian.
All normalization factors are obtained from the occupation basis. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Matrix Finset
variable {N : ℕ}

def fermi (β : ℝ) (i : Fin N) : ℝ :=
  1/(1 + Real.exp (2 * β * Real.cos (angle i)))

theorem fermi_mem (β : ℝ) (i : Fin N) : fermi β i ∈ Set.Ioo (0:ℝ) 1 := by
  rw [fermi,one_div]
  have hp := Real.exp_pos (2 * β * Real.cos (angle i))
  exact ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hp)⟩

def ham (N : ℕ) [NeZero N] : Op N :=
  ∑ x : Fin N, (star (site ann x) * site ann (x+1) + star (site ann (x+1)) * site ann x)

def gibbs (β : ℝ) (H : Op N) : Op N :=
  (trace (NormedSpace.exp ((- (β:ℂ)) • H)))⁻¹ • NormedSpace.exp ((- (β:ℂ)) • H)

def energy (b : Config N) : ℝ :=
  ∑ i, if b i then 2 * Real.cos (angle i) else 0

def partition (N : ℕ) (β : ℝ) : ℝ :=
  ∏ i : Fin N, (1 + Real.exp (-(2 * β * Real.cos (angle i))))

theorem partition_pos (N : ℕ) (β : ℝ) : 0 < partition N β := by
  apply prod_pos
  intro i _
  exact add_pos zero_lt_one (Real.exp_pos _)

theorem energy_diagonal (N : ℕ) :
    (∑ i : Fin N, ((2 * Real.cos (angle i) : ℝ) : ℂ) • (star (ann i) * ann i)) =
      diagonal (fun b : Config N => (energy b : ℂ)) := by
  ext b c : 1
  rw [Matrix.sum_apply,diagonal_apply]
  by_cases h : b = c
  · subst c
    rw [if_pos rfl,energy,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [ann_number,smul_apply,diagonal_apply_eq,smul_eq_mul]
    cases b i <;> simp
  · simp only [ann_number,smul_apply,diagonal_apply,if_neg h,smul_zero,sum_const_zero]

theorem energy_fermi (β : ℝ) (i : Fin N) (v : Bool) :
    Real.exp (-β * (if v then 2 * Real.cos (angle i) else 0)) =
      (1 + Real.exp (-(2 * β * Real.cos (angle i)))) *
        (if v then fermi β i else 1 - fermi β i) := by
  have hp := Real.exp_pos (2 * β * Real.cos (angle i))
  unfold fermi
  cases v
  · simp only [Bool.false_eq_true,if_false,mul_zero,Real.exp_zero,Real.exp_neg]
    field_simp
    ring
  · simp only [if_true, show -β * (2*Real.cos (angle i)) = -(2*β*Real.cos (angle i)) by ring,
      Real.exp_neg]
    field_simp
    ring

theorem energy_weight (β : ℝ) (b : Config N) :
    Real.exp (-β * energy b) = partition N β * weight (fermi β) b := by
  rw [energy,mul_sum,Real.exp_sum,partition,weight,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  exact energy_fermi β i (b i)

theorem exp_energy (N : ℕ) (β : ℝ) :
    NormedSpace.exp ((- (β:ℂ)) • diagonal (fun b : Config N => (energy b : ℂ))) =
      (partition N β : ℂ) • density (fermi β) := by
  rw [← diagonal_smul,Matrix.exp_diagonal,density,← diagonal_smul]
  apply congrArg diagonal
  funext b
  rw [Pi.coe_exp,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    ← Complex.exp_eq_exp_ℂ,← Complex.ofReal_neg,← Complex.ofReal_mul,
    ← Complex.ofReal_exp, energy_weight,Complex.ofReal_mul]

end PriceOfLocality.RingCAR
