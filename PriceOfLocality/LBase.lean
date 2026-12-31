import PriceOfLocality.LT02

/-! Basic objects for v7 §5. A cyclic multiset convention is not needed:
each zero has its algebraic multiplicity. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial

def rootsC (B : ℝ[X]) : Multiset ℂ := (B.map (algebraMap ℝ ℂ)).roots
def near (s : Multiset ℂ) (R : ℝ) : Multiset ℂ := s.filter (fun z => ‖z‖ < R)
def far (s : Multiset ℂ) (R : ℝ) : Multiset ℂ := s.filter (fun z => R ≤ ‖z‖)
def count (s : Multiset ℂ) (R : ℝ) : ℕ := (near s R).card
def mass (s : Multiset ℂ) (R : ℝ) : ℝ := ((near s R).map fun z => Real.log (R / ‖z‖)).sum
def factors (s : Multiset ℂ) (z : ℂ) : ℂ := (s.map fun w => 1 - z / w).prod
def height (B : ℝ[X]) : ℝ := Real.log (1 / B.eval 0)
def alpha (Y ρ η : ℝ) : ℝ := min (1/2) (η / (6.23 * Y + 10.35 * ρ))
def muLog (μ : ℝ → ℝ) : Prop := ∀ u : ℝ, 0 < u → u < 1 → Real.log (1/u) ≤ μ u

end PriceOfLocality.Lower
