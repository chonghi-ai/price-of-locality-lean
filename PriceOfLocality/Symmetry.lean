import PriceOfLocality.Circle
import PriceOfLocality.ParticleHole

/-! The two averages in Theorem 4.3. Every angle is available. -/
noncomputable section
namespace PriceOfLocality
open Polynomial Set

variable {m : ℕ} {δ β : ℝ} {u v : ℝ → ℝ}

/-- Normalize and reflect. Both averages are represented on the entire band. -/
theorem CircFeasible.reflect (h : CircFeasible m δ β u v) :
    ∃ a b : Polynomial ℝ, a.natDegree ≤ m ∧ b.natDegree ≤ m ∧
      (∀ x, a.eval (Real.cos x) =
        ((circMax u v)⁻¹ * u x + (circMax u v)⁻¹ * u (-x))/2) ∧
      (∀ x, b.eval (Real.cos x) =
        ((circMax u v)⁻¹ * v x + (circMax u v)⁻¹ * v (-x))/2) ∧
      ∀ t ∈ band, slice δ (circGap u v) (1/2 - target β t) (a.eval t) (b.eval t) := by
  obtain ⟨a,ha,ea⟩ := (h.gain.scale (circMax u v)⁻¹).evenPart
  obtain ⟨b,hb,eb⟩ := (h.loss.scale (circMax u v)⁻¹).evenPart
  refine ⟨a,b,ha,hb,ea,eb,?_⟩
  intro t ht
  obtain ⟨x,rfl⟩ := (show t ∈ range Real.cos from Real.range_cos.symm ▸ ht)
  rw [ea, eb, ← thermal_eq]
  have hh := h.normalized.1
  have hx := hh (-x)
  rw [thermal_neg] at hx
  exact slice_mean (hh x) hx

/-- In band coordinates the two particle-hole averages are precisely the
gain/loss swap at κ + π. This identity makes no finite-grid assumption. -/
theorem ph_at_angle (a b : Polynomial ℝ) (x : ℝ) :
    (phGain a b).eval (Real.cos x) =
      (a.eval (Real.cos x) + b.eval (Real.cos (x + Real.pi))) / 2 ∧
    (phLoss a b).eval (Real.cos x) =
      (b.eval (Real.cos x) + a.eval (Real.cos (x + Real.pi))) / 2 := by
  rw [Real.cos_add_pi, phLoss_eval, phGain_eval, phGain_eval, neg_neg, add_comm (b.eval _)]
  exact ⟨rfl, rfl⟩

/-- No loss of the guaranteed floor in either averaging step. -/
theorem CircFeasible.toLP (h : CircFeasible m δ β u v) :
    ∃ q o, LPFeasible m δ β q o (circGap u v) := by
  obtain ⟨a,b,ha,hb,_,_,hs⟩ := h.reflect
  exact particleHoleLP ha hb h.gap_mem.1.le hs

theorem CircFeasible.toPol (h : CircFeasible m δ β u v) :
    ∃ q o, PolFeasible m δ β q o ∧ circGap u v ≤ gap q := by
  obtain ⟨q,o,hl⟩ := h.toLP
  exact ⟨q,o,hl.toPol h.gap_mem.1,hl.le_gap h.gap_mem.1⟩

end PriceOfLocality
