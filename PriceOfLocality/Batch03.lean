import PriceOfLocality.Symmetry
import PriceOfLocality.Lift

/-! Theorem 4.3 (equality of suprema), and Proposition 4.5 for the full circle. -/
noncomputable section
namespace PriceOfLocality
open Polynomial Set

variable {m m' : ℕ} {δ δ' β β' : ℝ} {u v : ℝ → ℝ}

theorem circValue_le_polValue (m : ℕ) (δ β : ℝ) :
    circValue m δ β ≤ polValue m δ β := by
  have hl := valueWithZero_spec (S := polValues m δ β) (fun _ h => (polValues_mem h).2)
  apply (circValue_lub m δ β).2
  rintro r (rfl | ⟨u,v,h,rfl⟩)
  · exact (polValue_mem m δ β).1
  obtain ⟨q,o,hf,hle⟩ := h.toPol
  exact hle.trans (hl.1 (mem_insert_of_mem _ ⟨q,o,hf,rfl⟩))

theorem polValue_le_circValue (m : ℕ) (δ β : ℝ) :
    polValue m δ β ≤ circValue m δ β := by
  apply (valueWithZero_spec (S := polValues m δ β) (fun _ h => (polValues_mem h).2)).2
  rintro r (rfl | ⟨q,o,h,rfl⟩)
  · exact (circValue_mem m δ β).1
  exact (circValue_lub m δ β).1 (mem_insert_of_mem _ ⟨_,_,h.toCirc,h.lift_extrema.2.2.symm⟩)

theorem circValue_eq_polValue (m : ℕ) (δ β : ℝ) :
    circValue m δ β = polValue m δ β :=
  le_antisymm (circValue_le_polValue m δ β) (polValue_le_circValue m δ β)

theorem three_values (m : ℕ) (δ β : ℝ) :
    circValue m δ β = polValue m δ β ∧ polValue m δ β = lpValue m δ β :=
  ⟨circValue_eq_polValue m δ β, polValue_eq_lpValue m δ β⟩

theorem circValue_zero_iff (m : ℕ) (δ β : ℝ) :
    circValue m δ β = 0 ↔ ¬ ∃ u v, CircFeasible m δ β u v := by
  rw [circValue_eq_polValue, polValue_zero_iff]
  constructor
  · rintro h ⟨u,v,hf⟩
    obtain ⟨q,o,hp,_⟩ := hf.toPol
    exact h ⟨q,o,hp⟩
  · rintro h ⟨q,o,hp⟩
    exact h ⟨_,_,hp.toCirc⟩

theorem circValue_mono_range (hm : m ≤ m') (δ β : ℝ) :
    circValue m δ β ≤ circValue m' δ β := by
  rw [circValue_eq_polValue, circValue_eq_polValue]
  exact polValue_mono_range hm δ β

theorem circValue_mono_tolerance (m : ℕ) (hd : δ ≤ δ') (β : ℝ) :
    circValue m δ β ≤ circValue m δ' β := by
  rw [circValue_eq_polValue, circValue_eq_polValue]
  exact polValue_mono_tolerance m hd β

theorem circValue_antitone_beta (m : ℕ) (δ : ℝ) (hb : 0 < β') (hle : β' ≤ β) :
    circValue m δ β ≤ circValue m δ β' := by
  rw [circValue_eq_polValue, circValue_eq_polValue]
  exact polValue_antitone_beta m δ hb hle

/-- Apply the odd substitution to a polynomial representative of any feasible
full-circle input. Accuracy for a new temperature is not assumed or asserted. -/
theorem CircFeasible.comp_odd (h : CircFeasible m δ β u v) {p : Polynomial ℝ}
    (hp : ∀ t : ℝ, p.eval (-t) = -p.eval t) (hI : ∀ t ∈ band, p.eval t ∈ band) :
    ∃ q o, PolFeasible m δ β q o ∧
      Shape (m * p.natDegree) (q.comp p) (o.comp p) ∧
      (∀ t ∈ band, 0 < (q.comp p).eval t) ∧
      circGap u v ≤ gap (q.comp p) := by
  obtain ⟨q,o,hf,hg⟩ := h.toPol
  obtain ⟨hs,hq,hg'⟩ := hf.comp_odd hp hI
  exact ⟨q,o,hf,hs,hq,hg.trans hg'⟩

theorem empty_circle :
    (¬ ∃ u v, CircFeasible 1 (1/10) 4 u v) ∧ circValue 1 (1/10) 4 = 0 := by
  have he := (circValue_eq_polValue 1 (1/10) 4).trans empty_values.1
  exact ⟨(circValue_zero_iff _ _ _).1 he, he⟩

end PriceOfLocality
