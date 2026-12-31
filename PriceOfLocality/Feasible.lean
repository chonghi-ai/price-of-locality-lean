import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum

/-!
# Polynomial feasibility, Price of Locality v7, (2.2), (2.4), (4.4)

The order of parameters is m, δ, β. Both predicates are defined for real
tolerances. The estimates use only the hypotheses displayed in their types.
-/

noncomputable section
namespace PriceOfLocality

open Set Polynomial

def band : Set ℝ := Icc (-1) 1

def target (β t : ℝ) : ℝ := (1 / 2 : ℝ) * Real.tanh (β * t)

/-- The common polynomial part. Parity is on ℝ, the bound only on the band. -/
structure Shape (m : ℕ) (q o : Polynomial ℝ) : Prop where
  degQ : q.natDegree ≤ m
  degO : o.natDegree ≤ m
  evenQ : ∀ t : ℝ, q.eval (-t) = q.eval t
  oddO : ∀ t : ℝ, o.eval (-t) = -o.eval t
  amplitude : ∀ t ∈ band, |o.eval t| ≤ q.eval t / 2

/-- Equation (2.4). There is no normalization constraint here. -/
structure PolFeasible (m : ℕ) (δ β : ℝ) (q o : Polynomial ℝ) : Prop
    extends Shape m q o where
  positive : ∀ t ∈ band, 0 < q.eval t
  accuracy : ∀ t ∈ band, |o.eval t / q.eval t - target β t| ≤ δ

/-- Equation (4.4). The guaranteed floor r need not equal the actual ratio. -/
structure LPFeasible (m : ℕ) (δ β : ℝ) (q o : Polynomial ℝ) (r : ℝ) : Prop
    extends Shape m q o where
  nonneg : 0 ≤ r
  lower : ∀ t ∈ band, r ≤ q.eval t
  upper : ∀ t ∈ band, q.eval t ≤ 1
  residual : ∀ t ∈ band, |o.eval t - target β t * q.eval t| ≤ δ * q.eval t

def bandValues (q : Polynomial ℝ) : Set ℝ := (fun t => q.eval t) '' band

def bandMin (q : Polynomial ℝ) : ℝ := sInf (bandValues q)
def bandMax (q : Polynomial ℝ) : ℝ := sSup (bandValues q)

/-- Used in the optimization only with a strictly positive denominator polynomial. -/
def gap (q : Polynomial ℝ) : ℝ := bandMin q / bandMax q

/-- Raw set, with no zero inserted. -/
def polValues (m : ℕ) (δ β : ℝ) : Set ℝ :=
  {r | ∃ q o, PolFeasible m δ β q o ∧ r = gap q}

/-- Raw LP floors, including those attained at a degenerate polynomial. -/
def lpValues (m : ℕ) (δ β : ℝ) : Set ℝ :=
  {r | ∃ q o, LPFeasible m δ β q o r}

def valueWithZero (S : Set ℝ) : ℝ := sSup (insert (0 : ℝ) S)
def polValue (m : ℕ) (δ β : ℝ) : ℝ := valueWithZero (polValues m δ β)
def lpValue (m : ℕ) (δ β : ℝ) : ℝ := valueWithZero (lpValues m δ β)

theorem zero_mem_band : (0 : ℝ) ∈ band := by
  norm_num [band]

theorem lpZero (m : ℕ) (δ β : ℝ) : LPFeasible m δ β 0 0 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_, ?_, ?_⟩ <;> simp

theorem lpValues_zero (m : ℕ) (δ β : ℝ) : 0 ∈ lpValues m δ β :=
  ⟨0, 0, lpZero m δ β⟩

theorem polZero_excluded (m : ℕ) (δ β : ℝ) (o : Polynomial ℝ) :
    ¬ PolFeasible m δ β 0 o := by
  intro h
  simpa using h.positive 0 zero_mem_band

end PriceOfLocality
