import PriceOfLocality.EArc
import PriceOfLocality.FTrigZero

/-! Faithful product expectation and Fourier inversion recover every local
coefficient, then the original jump, including its odd part. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Fin.NatCast
variable {N m : ℕ}

theorem site_deriv_scalar (L : Op N)
    (hu : ∀ x, deriv (site ann x) L = 0)
    (hv : ∀ x, deriv (star (site ann x)) L = 0) : ∃ z : ℂ, L = z • (1 : Op N) := by
  apply deriv_scalar
  · intro i
    rw [deriv, fourier_difference L (par L) (forward ann i)]
    exact Finset.sum_eq_zero fun x _ => (congrArg (star (coeff i x) • ·) (hu x)).trans
      (smul_zero _)
  · intro i
    rw [deriv, fourier_difference L (par L) (forward_star ann i)]
    exact Finset.sum_eq_zero fun x _ => (congrArg (coeff i x • ·) (hv x)).trans (smul_zero _)

variable [NeZero N]

theorem zero_rates_derivatives {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Ioo (0:ℝ) 1)
    {x₀ : Fin N} {L : Op N} (hl : L ∈ arcAlg m x₀)
    (hg : ∀ x, gain m n x₀ L x = 0) (hd : ∀ x, loss m n x₀ L x = 0) (x : Fin N) :
    deriv (site ann x) L = 0 ∧ deriv (star (site ann x)) L = 0 := by
  have hu : ∀ j, gainVec m x₀ L j = 0 := by
    apply amp_zero
    intro t
    apply square_faithful hn
    simpa only [gain,neg_neg] using hg (-t)
  have hv : ∀ j, lossVec m x₀ L j = 0 :=
    amp_zero (fun t => square_faithful hn (hd t))
  by_cases hi : ∃ j : Fin (m+1), x = x₀ + (j.val : Fin N)
  · obtain ⟨j,rfl⟩ := hi
    exact ⟨hu j,hv j⟩
  · exact off_arc hl x (fun j hj => hi ⟨j,hj⟩)

theorem zero_rates_scalar {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Ioo (0:ℝ) 1)
    {x₀ : Fin N} {L : Op N} (hl : L ∈ arcAlg m x₀)
    (hg : ∀ x, gain m n x₀ L x = 0) (hd : ∀ x, loss m n x₀ L x = 0) :
    ∃ z : ℂ, L = z • (1 : Op N) :=
  site_deriv_scalar L (fun x => (zero_rates_derivatives hn hl hg hd x).1)
    (fun x => (zero_rates_derivatives hn hl hg hd x).2)

end PriceOfLocality.RingCAR
