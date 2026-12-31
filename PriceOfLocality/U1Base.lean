import PriceOfLocality.U2

/-! Half-grid factors for v7 §6.2. The signed factor has argument equal
to twice the argument of tanh. The ripple uses two symmetric nodes. -/
noncomputable section
namespace PriceOfLocality.U1
open Real

def node (y : ℝ) : ℝ := (1-exp (-y))/(1+exp (-y))

def ripple (h : ℝ) : ℝ := ∏' j : ℕ, node (((j:ℝ)+1/2)*h)^2

def delta (h : ℝ) : ℝ := ripple h ^ 2 / (1 + ripple h ^ 2)

end PriceOfLocality.U1
