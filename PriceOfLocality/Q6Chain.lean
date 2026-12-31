import PriceOfLocality.Q6Restrict
import PriceOfLocality.C6Correct
import PriceOfLocality.W6Main

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain
variable {n p : ℝ → ℝ} {x : Fin k → ℤ}

theorem chain_valid (hn : symbol n) (hx : Function.Injective x) :
    admissible (restrictC (dataK n) x) := by
  refine ⟨?_,fun u => quad_mem hn hx u⟩
  ext i j
  simp only [conjTranspose_apply,restrictC,of_apply,dataK,four_star hn,neg_sub]

theorem chain_reduction (hn : symbol n) (hx : Function.Injective x) :
    ∃ ρ, gaussian (restrictC (dataK n) x) ρ ∧
      ∀ w : List (Letter k), ev ρ (localWord w) = omega (dataK n) (mon (w.map (label x))) := by
  have e : distinct (dataK n) x := by
    intro i j
    simp [dataK,sub_eq_zero,hx.eq_iff]
  obtain ⟨ρ,hρ,h⟩ := restrict_exists e (chain_valid hn hx)
  exact ⟨ρ,hρ,fun w => by rw [h,omega_wick (symbol_available hn),List.length_map]⟩

def accuracy (C D : Mat k) (ρ σ : Op k) (δ : ℝ) :=
  ∃ (h : (D-C).IsHermitian) (g : (σ-ρ).IsHermitian),
    2 * opNorm h ≤ traceNorm g ∧ traceNorm g ≤ 2 * traceNorm h ∧
    2 * traceNorm h ≤ 2*k*δ

theorem chain_marginals (hn : symbol n) (hp : symbol p) (hx : Function.Injective x) :
    ∃ ρ σ, gaussian (restrictC (dataK n) x) ρ ∧ gaussian (restrictC (dataK p) x) σ ∧
    (∀ w : List (Letter k), ev ρ (localWord w) = omega (dataK n) (mon (w.map (label x)))) ∧
    (∀ w : List (Letter k), ev σ (localWord w) = omega (dataK p) (mon (w.map (label x)))) ∧
    accuracy (restrictC (dataK p) x) (restrictC (dataK n) x) σ ρ (chainError n p) := by
  obtain ⟨ρ,hρ,hr⟩ := chain_reduction hn hx
  obtain ⟨σ,hσ,hs⟩ := chain_reduction hp hx
  exact ⟨ρ,σ,hρ,hσ,hr,hs,_,_,marginal_accuracy (chain_valid hp hx) (chain_valid hn hx) hσ hρ
    (chainError_nonneg hn hp) (quad_error hn hp hx)⟩


end PriceOfLocality.Marginal
