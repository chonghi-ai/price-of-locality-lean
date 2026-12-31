import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace PriceOfLocality.RingCAR
open Real

abbrev Config (N : ℕ) := Fin N → Bool
abbrev Op (N : ℕ) := Matrix (Config N) (Config N) ℂ

def angle {N : ℕ} (i : Fin N) : ℝ := 2 * Real.pi * i.val / N

end PriceOfLocality.RingCAR
