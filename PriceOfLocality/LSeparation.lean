import PriceOfLocality.LBase

/-! The specialized external input of (5.10). It is only used for
positive roots and the reciprocal quotient on the positive interval. -/
noncomputable section
namespace PriceOfLocality.Lower
open Set Real

def realRatio (u : Multiset ℝ) (t : ℝ) :=
  (u.map fun x => ((x-t)/(x+t))^2).prod

def separation (μ : ℝ → ℝ) : Prop :=
  ∀ (u : Multiset ℝ) (a b v : ℝ), (∀ x ∈ u, 0 < x) → 1 ≤ u.card →
    0 < a → a < b → 0 < v → v < 1 →
    (∀ t ∈ Icc a b, realRatio u t ≤ v) →
    μ v * μ (a / b) / π^2 ≤ u.card

end PriceOfLocality.Lower
