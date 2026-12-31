import PriceOfLocality.FDFT
import PriceOfLocality.FTrace
import PriceOfLocality.Trig

/-! Operator-valued Fourier amplitudes and their Gram forms. -/
noncomputable section
namespace PriceOfLocality.RingCAR

variable {N m : ℕ}

def square (ρ X : Op N) : ℝ := (ev ρ (star X * X)).re

def amp (U : Fin (m+1) → Op N) (x : ℝ) : Op N :=
  ∑ j : Fin (m+1), wave (x * j.val) • U j

end PriceOfLocality.RingCAR
