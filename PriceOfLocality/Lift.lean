import PriceOfLocality.Circle

/-! Lift an interval pair to gain/loss rates, without a jump realization. -/
noncomputable section
namespace PriceOfLocality
open Polynomial Set

def gainRate (q o : Polynomial ℝ) (x : ℝ) : ℝ := (pump q o).eval (Real.cos x)
def lossRate (q o : Polynomial ℝ) (x : ℝ) : ℝ := (pump q o).eval (-Real.cos x)

variable {m : ℕ} {δ β : ℝ} {q o : Polynomial ℝ}

theorem Shape.rate_modes (h : Shape m q o) :
    Trig m (gainRate q o) ∧ Trig m (lossRate q o) := by
  have hd : ((pump q o).comp (-X)).natDegree ≤ m :=
    natDegree_comp_le.trans (by simpa using h.pump_degree)
  refine ⟨trig_of_poly h.pump_degree, ?_⟩
  simpa only [lossRate, eval_comp, eval_neg, eval_X] using trig_of_poly hd

theorem Shape.rate_sum (h : Shape m q o) (x : ℝ) :
    gainRate q o x + lossRate q o x = q.eval (Real.cos x) :=
  h.pump_sum (Real.cos x)

theorem PolFeasible.toCirc (h : PolFeasible m δ β q o) :
    CircFeasible m δ β (gainRate q o) (lossRate q o) := by
  obtain ⟨hg,hl⟩ := h.rate_modes
  refine ⟨hg,hl,fun x => (h.pump_bounds (Real.cos_mem_Icc x)).1,?_,?_,?_⟩
  · intro x
    have hn : -Real.cos x ∈ band := by
      rw [← Real.cos_add_pi]
      exact Real.cos_mem_Icc _
    exact (h.pump_bounds hn).1
  · intro x
    rw [h.rate_sum]
    exact h.positive _ (Real.cos_mem_Icc x)
  · intro x
    rw [h.rate_sum, thermal_eq]
    exact h.pump_accuracy (Real.cos_mem_Icc x)

/-- Surjectivity of cosine gives exact equality of all total-rate values. -/
theorem Shape.rate_range (h : Shape m q o) :
    circRange (gainRate q o) (lossRate q o) = bandValues q := by
  unfold circRange
  simp only [h.rate_sum]
  change range ((fun t => q.eval t) ∘ Real.cos) = _
  rw [range_comp, Real.range_cos]
  rfl

theorem PolFeasible.lift_extrema (h : PolFeasible m δ β q o) :
    circMin (gainRate q o) (lossRate q o) = bandMin q ∧
    circMax (gainRate q o) (lossRate q o) = bandMax q ∧
    circGap (gainRate q o) (lossRate q o) = gap q := by
  simp only [circGap, circMin, circMax, h.rate_range, gap, bandMin, bandMax,
    and_self]

/-- The nonconstant interval example lifts on the entire circle. -/
theorem witness_full_circle :
    CircFeasible 2 (1/4) 1 (gainRate witnessQ witnessO) (lossRate witnessQ witnessO) ∧
    circMin (gainRate witnessQ witnessO) (lossRate witnessQ witnessO) = 1/2 ∧
    circMax (gainRate witnessQ witnessO) (lossRate witnessQ witnessO) = 1 ∧
    circGap (gainRate witnessQ witnessO) (lossRate witnessQ witnessO) = 1/2 := by
  obtain ⟨hl,hu,hg⟩ := witness_feasible.lift_extrema
  exact ⟨witness_feasible.toCirc, hl.trans witness_min, hu.trans witness_max, hg.trans witness_gap⟩

end PriceOfLocality
