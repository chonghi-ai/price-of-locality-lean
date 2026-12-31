import PriceOfLocality.Batch03
import PriceOfLocality.Compact
import PriceOfLocality.Boundary

/-! Theorem 4.3, attainment. The closed LP is compact before any division.
A positive optimal floor then yields normalized optimizers in both other models. -/
noncomputable section
namespace PriceOfLocality
open Set

theorem lpValue_isGreatest (m : ℕ) (δ β : ℝ) :
    IsGreatest (lpValues m δ β) (lpValue m δ β) := by
  obtain ⟨q,o,h⟩ := lpValue_attained m δ β
  have H := valueWithZero_spec (S := lpValues m δ β) (fun _ hr => (lpValues_mem hr).2)
  exact ⟨⟨q,o,h⟩, fun _ hr => H.1 (mem_insert_of_mem _ hr)⟩

/-- After normalization the minimum must equal the optimal floor. -/
theorem positive_normalized {m : ℕ} {δ β : ℝ} (hp : 0 < lpValue m δ β) :
    ∃ q o, LPFeasible m δ β q o (lpValue m δ β) ∧ PolFeasible m δ β q o ∧
      bandMax q = 1 ∧ bandMin q = lpValue m δ β ∧ gap q = polValue m δ β := by
  obtain ⟨q,o,h⟩ := lpValue_attained m δ β
  obtain ⟨hn,hm⟩ := h.normalize hp
  have hf := hn.toPol hp
  have hlo := hn.le_gap hp
  have hhi := (lpValue_isGreatest m δ β).2 ⟨_,_,hf.toLP⟩
  have he := le_antisymm hhi hlo
  refine ⟨_,_,hn,hf,hm,?_,he.trans (polValue_eq_lpValue m δ β).symm⟩
  simpa only [gap,hm,div_one] using he

/-- The same q,o give all three optima and a normalized total rate. -/
theorem positive_attainment {m : ℕ} {δ β : ℝ} (hp : 0 < circValue m δ β) :
    ∃ q o, LPFeasible m δ β q o (lpValue m δ β) ∧ PolFeasible m δ β q o ∧
      bandMax q = 1 ∧ bandMin q = lpValue m δ β ∧ gap q = polValue m δ β ∧
      CircFeasible m δ β (gainRate q o) (lossRate q o) ∧
      circMax (gainRate q o) (lossRate q o) = 1 ∧
      circGap (gainRate q o) (lossRate q o) = circValue m δ β := by
  rw [circValue_eq_polValue,polValue_eq_lpValue] at hp
  obtain ⟨q,o,hl,hf,hm,hn,hg⟩ := positive_normalized hp
  obtain ⟨_,hM,hG⟩ := hf.lift_extrema
  exact ⟨q,o,hl,hf,hm,hn,hg,hf.toCirc,hM.trans hm,
    hG.trans (hg.trans (circValue_eq_polValue m δ β).symm)⟩

/-- A zero optimum is attained in the LP only. -/
theorem zero_attainment {m : ℕ} {δ β : ℝ} (hz : lpValue m δ β = 0) :
    LPFeasible m δ β 0 0 (lpValue m δ β) ∧
    (¬ ∃ q o, PolFeasible m δ β q o) ∧ (¬ ∃ u v, CircFeasible m δ β u v) := by
  have hp := (polValue_eq_lpValue m δ β).trans hz
  exact ⟨hz.symm ▸ lpZero m δ β, (polValue_zero_iff m δ β).1 hp,
    (circValue_zero_iff m δ β).1 ((circValue_eq_polValue m δ β).trans hp)⟩

/-- The continuous-symbol optimization statement of Theorem 4.3. -/
theorem exact_reduction (m : ℕ) (δ β : ℝ) :
    circValue m δ β = polValue m δ β ∧
    polValue m δ β = lpValue m δ β ∧
    IsGreatest (lpValues m δ β) (lpValue m δ β) ∧
    (0 < lpValue m δ β → ∃ q o, LPFeasible m δ β q o (lpValue m δ β) ∧
      bandMax q = 1 ∧ bandMin q = lpValue m δ β) := by
  obtain ⟨he,hf⟩ := three_values m δ β
  refine ⟨he,hf,lpValue_isGreatest m δ β,fun hp => ?_⟩
  obtain ⟨q,o,hl,_,hm,hn,_⟩ := positive_normalized hp
  exact ⟨q,o,hl,hm,hn⟩

end PriceOfLocality
