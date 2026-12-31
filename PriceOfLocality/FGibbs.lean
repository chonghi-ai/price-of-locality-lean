import PriceOfLocality.FGibbsBase
import PriceOfLocality.FDFTHopping

/-! The product density is the Gibbs state of the periodic hopping operator. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Matrix

theorem ham_diagonal (N : ℕ) [NeZero N] :
    ham N = diagonal (fun b : Config N => (energy b : ℂ)) :=
  (hopping ann).trans (energy_diagonal N)

theorem ham_star (N : ℕ) [NeZero N] : star (ham N) = ham N := by
  rw [ham_diagonal]
  ext b c : 1
  by_cases h : b = c
  · subst c
    simp [Matrix.star_apply]
  · simp [Matrix.star_apply,h,Ne.symm h]

theorem gibbs_numerator (N : ℕ) [NeZero N] (β : ℝ) :
    NormedSpace.exp ((- (β:ℂ)) • ham N) = (partition N β : ℂ) • density (fermi β) := by
  rw [ham_diagonal,exp_energy]

theorem gibbs_trace (N : ℕ) [NeZero N] (β : ℝ) :
    trace (NormedSpace.exp ((- (β:ℂ)) • ham N)) = (partition N β : ℂ) := by
  rw [gibbs_numerator,trace_smul,trace_density,smul_eq_mul,mul_one]

theorem gibbs_trace_ne (N : ℕ) [NeZero N] (β : ℝ) :
    trace (NormedSpace.exp ((- (β:ℂ)) • ham N)) ≠ 0 := by
  rw [gibbs_trace,Complex.ofReal_ne_zero]
  exact (partition_pos N β).ne'

theorem gibbs_eq (N : ℕ) [NeZero N] (β : ℝ) :
    gibbs β (ham N) = density (fermi β) := by
  have hp := gibbs_trace_ne N β
  rw [gibbs_trace] at hp
  rw [gibbs,gibbs_trace,gibbs_numerator,smul_smul,inv_mul_cancel₀ hp,one_smul]

end PriceOfLocality.RingCAR
