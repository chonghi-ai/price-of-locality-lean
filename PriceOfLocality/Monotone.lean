import PriceOfLocality.Batch01

/-!
# Proposition 4.5 for the polynomial objective (2.4)

Odd substitution preserves the shape, strict positivity and gap lower bound.
For a change in inverse temperature the particular linear substitution also
transports the target exactly.
-/

noncomputable section
namespace PriceOfLocality

open Set Polynomial

variable {m m' : ℕ} {δ δ' β β' : ℝ} {q o p : Polynomial ℝ}

/-- Widening the range or tolerance does not discard any feasible pair. -/
theorem PolFeasible.weaken (h : PolFeasible m δ β q o) (hm : m ≤ m') (hd : δ ≤ δ') :
    PolFeasible m' δ' β q o :=
  ⟨⟨h.degQ.trans hm, h.degO.trans hm, h.evenQ, h.oddO, h.amplitude⟩,
   h.positive, fun t ht => (h.accuracy t ht).trans hd⟩

/-- Transfer between optimization problems by a pointwise comparison, including
the case where the source problem has no strictly positive denominator. -/
theorem polValue_le_of_transfer
    (ht : ∀ q o, PolFeasible m δ β q o →
      ∃ q' o', PolFeasible m' δ' β' q' o' ∧ gap q ≤ gap q') :
    polValue m δ β ≤ polValue m' δ' β' := by
  have h₁ := valueWithZero_spec (S := polValues m δ β) (fun _ h => (polValues_mem h).2)
  have h₂ := valueWithZero_spec (S := polValues m' δ' β') (fun _ h => (polValues_mem h).2)
  apply h₁.2
  rintro r (rfl | ⟨u, v, h, rfl⟩)
  · exact (polValue_mem m' δ' β').1
  · obtain ⟨u', v', hf, hg⟩ := ht u v h
    exact hg.trans (h₂.1 (mem_insert_of_mem _ ⟨u', v', hf, rfl⟩))

theorem polValue_mono_range (hm : m ≤ m') (δ β : ℝ) :
    polValue m δ β ≤ polValue m' δ β :=
  polValue_le_of_transfer fun q o h => ⟨q, o, h.weaken hm le_rfl, le_rfl⟩

theorem polValue_mono_tolerance (m : ℕ) (hd : δ ≤ δ') (β : ℝ) :
    polValue m δ β ≤ polValue m δ' β :=
  polValue_le_of_transfer fun q o h => ⟨q, o, h.weaken le_rfl hd, le_rfl⟩

/-- The degree budget multiplies by the actual degree of the substitution. -/
theorem Shape.comp_odd (h : Shape m q o) (hp : ∀ t : ℝ, p.eval (-t) = -p.eval t)
    (hI : ∀ t ∈ band, p.eval t ∈ band) :
    Shape (m * p.natDegree) (q.comp p) (o.comp p) := by
  refine ⟨natDegree_comp_le.trans (Nat.mul_le_mul_right _ h.degQ),
    natDegree_comp_le.trans (Nat.mul_le_mul_right _ h.degO), ?_, ?_, ?_⟩
  · intro t
    rw [eval_comp, eval_comp, hp, h.evenQ]
  · intro t
    rw [eval_comp, eval_comp, hp, h.oddO]
  · intro t ht
    rw [eval_comp, eval_comp]
    exact h.amplitude _ (hI t ht)

/-- Restriction of a positive denominator to a subset of its original values. -/
theorem gap_le_comp_of_maps_band (hq : ∀ t ∈ band, 0 < q.eval t)
    (hI : ∀ t ∈ band, p.eval t ∈ band) :
    (∀ t ∈ band, 0 < (q.comp p).eval t) ∧ gap q ≤ gap (q.comp p) := by
  have hpos : ∀ t ∈ band, 0 < (q.comp p).eval t := by
    intro t ht
    rw [eval_comp]
    exact hq _ (hI t ht)
  have hsub : bandValues (q.comp p) ⊆ bandValues q := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨p.eval t, hI t ht, eval_comp.symm⟩
  obtain ⟨hmin, _, hmax⟩ := extrema_pos hpos
  exact ⟨hpos, div_le_div₀ hmin.le ((bandMin_spec q).2 (hsub (bandMin_spec _).1))
    hmax ((bandMax_spec q).2 (hsub (bandMax_spec _).1))⟩

theorem PolFeasible.comp_odd (h : PolFeasible m δ β q o)
    (hp : ∀ t : ℝ, p.eval (-t) = -p.eval t) (hI : ∀ t ∈ band, p.eval t ∈ band) :
    Shape (m * p.natDegree) (q.comp p) (o.comp p) ∧
    (∀ t ∈ band, 0 < (q.comp p).eval t) ∧ gap q ≤ gap (q.comp p) :=
  ⟨h.toShape.comp_odd hp hI, gap_le_comp_of_maps_band h.positive hI⟩

/-- Exact transport of the target at a smaller positive inverse temperature. -/
theorem PolFeasible.scale_beta (h : PolFeasible m δ β q o)
    (hb : 0 < β') (hle : β' ≤ β) :
    PolFeasible m δ β' (q.comp (C (β' / β) * X)) (o.comp (C (β' / β) * X)) ∧
      gap q ≤ gap (q.comp (C (β' / β) * X)) := by
  let p : Polynomial ℝ := C (β' / β) * X
  have hβ : 0 < β := hb.trans_le hle
  have hc : 0 < β' / β := div_pos hb hβ
  have hc' : β' / β ≤ 1 := (div_le_one hβ).2 hle
  have ho : ∀ t : ℝ, p.eval (-t) = -p.eval t := by
    intro t
    simp [p]
  have hI : ∀ t ∈ band, p.eval t ∈ band := by
    intro t ht
    have lb := mul_le_mul_of_nonneg_left ht.1 hc.le
    have ub := mul_le_mul_of_nonneg_left ht.2 hc.le
    rw [mul_neg_one] at lb
    rw [mul_one] at ub
    change (C (β' / β) * X).eval t ∈ band
    rw [eval_mul, eval_C, eval_X]
    exact ⟨(neg_le_neg hc').trans lb, ub.trans hc'⟩
  have hD : m * p.natDegree ≤ m := by
    have h1 : p.natDegree ≤ 1 := (natDegree_C_mul_le _ X).trans natDegree_X.le
    simpa using Nat.mul_le_mul_left m h1
  obtain ⟨hs, hpos, hg⟩ := h.comp_odd ho hI
  have hf : PolFeasible (m * p.natDegree) δ β' (q.comp p) (o.comp p) := by
    refine ⟨hs, hpos, ?_⟩
    intro t ht
    have he : target β' t = target β (p.eval t) := by
      unfold target
      simp only [p, eval_mul, eval_C, eval_X, ← mul_assoc, mul_div_cancel₀ _ hβ.ne']
    rw [eval_comp, eval_comp, he]
    exact h.accuracy _ (hI t ht)
  exact ⟨hf.weaken hD le_rfl, hg⟩

theorem polValue_antitone_beta (m : ℕ) (δ : ℝ) (hb : 0 < β') (hle : β' ≤ β) :
    polValue m δ β ≤ polValue m δ β' := by
  apply polValue_le_of_transfer
  intro q o h
  exact ⟨_, _, h.scale_beta hb hle⟩

end PriceOfLocality
