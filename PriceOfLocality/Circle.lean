import PriceOfLocality.Trig
import PriceOfLocality.Thermal

/-! Full-circle optimization of §2.2. Angles run through all of ℝ.
The real trigonometric degree constraint supplies periodicity and continuity. -/
noncomputable section
namespace PriceOfLocality
open Set

/-- u is gain, v is loss. No symmetry or normalization is required. -/
structure CircFeasible (m : ℕ) (δ β : ℝ) (u v : ℝ → ℝ) : Prop where
  gain : Trig m u
  loss : Trig m v
  gain_nonneg : ∀ x, 0 ≤ u x
  loss_nonneg : ∀ x, 0 ≤ v x
  positive : ∀ x, 0 < u x + v x
  accuracy : ∀ x, |u x / (u x + v x) - thermal β x| ≤ δ

def circRange (u v : ℝ → ℝ) : Set ℝ := range (fun x => u x + v x)
def circMin (u v : ℝ → ℝ) : ℝ := sInf (circRange u v)
def circMax (u v : ℝ → ℝ) : ℝ := sSup (circRange u v)
def circGap (u v : ℝ → ℝ) : ℝ := circMin u v / circMax u v
def circValues (m : ℕ) (δ β : ℝ) : Set ℝ :=
  {r | ∃ u v, CircFeasible m δ β u v ∧ r = circGap u v}
def circValue (m : ℕ) (δ β : ℝ) : ℝ := valueWithZero (circValues m δ β)

variable {m : ℕ} {δ β r : ℝ} {u v : ℝ → ℝ}

theorem CircFeasible.range_compact (h : CircFeasible m δ β u v) :
    IsCompact (circRange u v) := by
  have ht := h.gain.add h.loss
  unfold circRange
  rw [← ht.periodic.image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image ht.continuous

theorem CircFeasible.extrema (h : CircFeasible m δ β u v) :
    IsLeast (circRange u v) (circMin u v) ∧ IsGreatest (circRange u v) (circMax u v) := by
  have hn : (circRange u v).Nonempty := ⟨_, 0, rfl⟩
  exact ⟨h.range_compact.isLeast_sInf hn, h.range_compact.isGreatest_sSup hn⟩

theorem CircFeasible.pos_bounds (h : CircFeasible m δ β u v) :
    0 < circMin u v ∧ circMin u v ≤ circMax u v ∧ 0 < circMax u v := by
  obtain ⟨⟨⟨x,hx⟩,hle⟩,hmax⟩ := h.extrema
  have hpos : 0 < circMin u v := hx ▸ h.positive x
  have hle' := hle hmax.1
  exact ⟨hpos, hle', hpos.trans_le hle'⟩

theorem CircFeasible.gap_mem (h : CircFeasible m δ β u v) :
    circGap u v ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨hl,hle,hu⟩ := h.pos_bounds
  exact ⟨div_pos hl hu, (div_le_one hu).mpr hle⟩

theorem circValues_mem (hr : r ∈ circValues m δ β) : r ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨_,_,h,rfl⟩ := hr
  exact h.gap_mem

theorem circValue_lub (m : ℕ) (δ β : ℝ) :
    IsLUB (insert 0 (circValues m δ β)) (circValue m δ β) :=
  valueWithZero_spec (fun _ hr => (circValues_mem hr).2)

theorem circValue_mem (m : ℕ) (δ β : ℝ) : circValue m δ β ∈ Icc (0 : ℝ) 1 :=
  valueWithZero_mem (fun _ hr => (circValues_mem hr).2)

/-- The normalized pair has exact minimum equal to the original gap and maximum one. -/
theorem CircFeasible.normalized (h : CircFeasible m δ β u v) :
    (∀ x, slice δ (circGap u v) (thermal β x)
      ((circMax u v)⁻¹ * u x) ((circMax u v)⁻¹ * v x)) ∧
    (∃ x, (circMax u v)⁻¹ * u x + (circMax u v)⁻¹ * v x = circGap u v) ∧
    (∃ x, (circMax u v)⁻¹ * u x + (circMax u v)⁻¹ * v x = 1) := by
  obtain ⟨⟨⟨x,hx⟩,hl⟩,⟨⟨y,hy⟩,hu⟩⟩ := h.extrema
  have hm := h.pos_bounds.2.2
  refine ⟨fun t => slice_normalize (h.gain_nonneg t) (h.loss_nonneg t)
    (h.positive t) hm (hl ⟨t,rfl⟩) (hu ⟨t,rfl⟩) (h.accuracy t), ⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · change u x + v x = circMin u v at hx
    rw [← mul_add, hx, ← div_eq_inv_mul, circGap]
  · change u y + v y = circMax u v at hy
    rw [← mul_add, hy, inv_mul_cancel₀ hm.ne']

end PriceOfLocality
