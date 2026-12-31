import PriceOfLocality.Batch04

/-! D1. The full circle at an arbitrary filling. The only symmetry used here
is reflection in the angle. Gain and loss are independent functions. -/

noncomputable section
namespace PriceOfLocality
open Polynomial Set

/-- Occupation at energy coordinate t = cos κ and Fermi level c. -/
def fillTarget (β c t : ℝ) : ℝ := 1 / (1 + Real.exp (2 * β * (t - c)))

structure FillFeasible (m : ℕ) (δ β c : ℝ) (u v : ℝ → ℝ) : Prop where
  gain : Trig m u
  loss : Trig m v
  gain_nonneg : ∀ x, 0 ≤ u x
  loss_nonneg : ∀ x, 0 ≤ v x
  positive : ∀ x, 0 < u x + v x
  accuracy : ∀ x, |u x / (u x + v x) - fillTarget β c (Real.cos x)| ≤ δ

def fillValues (m : ℕ) (δ β c : ℝ) : Set ℝ :=
  {r | ∃ u v, FillFeasible m δ β c u v ∧ r = circGap u v}

def fillValue (m : ℕ) (δ β c : ℝ) : ℝ := valueWithZero (fillValues m δ β c)

variable {m : ℕ} {δ β c r : ℝ} {u v : ℝ → ℝ}

theorem fillFeasible_zero_iff :
    FillFeasible m δ β 0 u v ↔ CircFeasible m δ β u v := by
  constructor
  · intro h
    refine ⟨h.gain, h.loss, h.gain_nonneg, h.loss_nonneg, h.positive, ?_⟩
    simpa only [thermal, fillTarget, sub_zero] using h.accuracy
  · intro h
    refine ⟨h.gain, h.loss, h.gain_nonneg, h.loss_nonneg, h.positive, ?_⟩
    simpa only [thermal, fillTarget, sub_zero] using h.accuracy

theorem fillValue_zero_level (m : ℕ) (δ β : ℝ) :
    fillValue m δ β 0 = circValue m δ β := by
  simp only [fillValue, circValue, fillValues, circValues, fillFeasible_zero_iff]

theorem FillFeasible.extrema (h : FillFeasible m δ β c u v) :
    IsLeast (circRange u v) (circMin u v) ∧
    IsGreatest (circRange u v) (circMax u v) := by
  have hT := h.gain.add h.loss
  have hC : IsCompact (circRange u v) := by
    unfold circRange
    rw [← hT.periodic.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image hT.continuous
  have hN : (circRange u v).Nonempty := ⟨_, 0, rfl⟩
  exact ⟨hC.isLeast_sInf hN, hC.isGreatest_sSup hN⟩

theorem FillFeasible.pos_bounds (h : FillFeasible m δ β c u v) :
    0 < circMin u v ∧ circMin u v ≤ circMax u v ∧ 0 < circMax u v := by
  obtain ⟨⟨⟨x,hx⟩,hl⟩,hu⟩ := h.extrema
  have hp : 0 < circMin u v := hx ▸ h.positive x
  have hm := hl hu.1
  exact ⟨hp, hm, hp.trans_le hm⟩

theorem FillFeasible.gap_mem (h : FillFeasible m δ β c u v) :
    circGap u v ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨hl,hm,hu⟩ := h.pos_bounds
  exact ⟨div_pos hl hu, (div_le_one hu).mpr hm⟩

theorem fillValues_mem (h : r ∈ fillValues m δ β c) : r ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨_, _, h, rfl⟩ := h
  exact h.gap_mem

theorem fillValue_lub (m : ℕ) (δ β c : ℝ) :
    IsLUB (insert 0 (fillValues m δ β c)) (fillValue m δ β c) :=
  valueWithZero_spec (fun _ h => (fillValues_mem h).2)

theorem fillValue_zero_iff (m : ℕ) (δ β c : ℝ) :
    fillValue m δ β c = 0 ↔ ¬ ∃ u v, FillFeasible m δ β c u v := by
  have hub := fillValue_lub m δ β c
  constructor
  · rintro he ⟨u,v,hf⟩
    have h := hub.1 (mem_insert_of_mem _ ⟨u,v,hf,rfl⟩)
    exact hf.gap_mem.1.not_ge (h.trans he.le)
  · intro hn
    refine le_antisymm (hub.2 ?_) (hub.1 (mem_insert _ _))
    rintro r (rfl | ⟨u,v,h,_⟩)
    · exact le_rfl
    · exact False.elim (hn ⟨u,v,h⟩)

/-- Normalize and average the two rates separately at κ and -κ.
The inequalities apply at every t in the band, including the endpoints. -/
theorem FillFeasible.reflect (h : FillFeasible m δ β c u v) :
    ∃ a b : Polynomial ℝ, a.natDegree ≤ m ∧ b.natDegree ≤ m ∧
      (∀ x, a.eval (Real.cos x) =
        ((circMax u v)⁻¹ * u x + (circMax u v)⁻¹ * u (-x))/2) ∧
      (∀ x, b.eval (Real.cos x) =
        ((circMax u v)⁻¹ * v x + (circMax u v)⁻¹ * v (-x))/2) ∧
      ∀ t ∈ band, slice δ (circGap u v) (fillTarget β c t) (a.eval t) (b.eval t) := by
  obtain ⟨a,ha,ea⟩ := (h.gain.scale (circMax u v)⁻¹).evenPart
  obtain ⟨b,hb,eb⟩ := (h.loss.scale (circMax u v)⁻¹).evenPart
  have hh (x : ℝ) : slice δ (circGap u v) (fillTarget β c (Real.cos x))
      ((circMax u v)⁻¹ * u x) ((circMax u v)⁻¹ * v x) :=
    slice_normalize (h.gain_nonneg x) (h.loss_nonneg x) (h.positive x)
      h.pos_bounds.2.2 (h.extrema.1.2 ⟨x,rfl⟩) (h.extrema.2.2 ⟨x,rfl⟩) (h.accuracy x)
  refine ⟨a,b,ha,hb,ea,eb,?_⟩
  intro t ht
  obtain ⟨x,rfl⟩ := (show t ∈ range Real.cos from Real.range_cos.symm ▸ ht)
  rw [ea, eb]
  have hn := hh (-x)
  rw [Real.cos_neg] at hn
  exact slice_mean (hh x) hn

end PriceOfLocality
