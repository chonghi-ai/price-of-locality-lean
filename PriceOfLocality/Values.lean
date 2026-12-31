import PriceOfLocality.Feasible

/-!
# Extrema and optimal values

No equality of the two optimizations is used or asserted. Extrema are for one
fixed polynomial. The outer optimization is a supremum, with no attainment axiom.
-/

noncomputable section
namespace PriceOfLocality

open Set Polynomial

theorem bandMin_spec (q : Polynomial ℝ) : IsLeast (bandValues q) (bandMin q) := by
  obtain ⟨a, ha, h⟩ := isCompact_Icc.exists_isMinOn
    (show band.Nonempty from ⟨0, zero_mem_band⟩) q.continuousOn
  have e : IsLeast (bandValues q) (q.eval a) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact h ht
  unfold bandMin
  rw [e.csInf_eq]
  exact e

theorem bandMax_spec (q : Polynomial ℝ) : IsGreatest (bandValues q) (bandMax q) := by
  obtain ⟨a, ha, h⟩ := isCompact_Icc.exists_isMaxOn
    (show band.Nonempty from ⟨0, zero_mem_band⟩) q.continuousOn
  have e : IsGreatest (bandValues q) (q.eval a) := by
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact h ht
  unfold bandMax
  rw [e.csSup_eq]
  exact e

theorem extrema_pos {q : Polynomial ℝ} (h : ∀ t ∈ band, 0 < q.eval t) :
    0 < bandMin q ∧ bandMin q ≤ bandMax q ∧ 0 < bandMax q := by
  have hp : 0 < bandMin q := by
    obtain ⟨a, ha, e⟩ := (bandMin_spec q).1
    exact e ▸ h a ha
  have hl := (bandMin_spec q).2 (bandMax_spec q).1
  exact ⟨hp, hl, hp.trans_le hl⟩

variable {m : ℕ} {δ β : ℝ} {q o : Polynomial ℝ} {r : ℝ}

theorem PolFeasible.gap_mem (h : PolFeasible m δ β q o) : gap q ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨hp, hle, hp'⟩ := extrema_pos h.positive
  exact ⟨div_pos hp hp', (div_le_one hp').2 hle⟩

theorem polValues_mem (h : r ∈ polValues m δ β) : r ∈ Ioc (0 : ℝ) 1 := by
  obtain ⟨q, o, hf, rfl⟩ := h
  exact hf.gap_mem

theorem lpValues_mem (h : r ∈ lpValues m δ β) : r ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨q, o, hf⟩ := h
  exact ⟨hf.nonneg, (hf.lower 0 zero_mem_band).trans (hf.upper 0 zero_mem_band)⟩

/-- Common real supremum rules. Only an upper bound on the raw set is needed. -/
theorem valueWithZero_spec {S : Set ℝ} (hS : ∀ r ∈ S, r ≤ 1) :
    IsLUB (insert (0 : ℝ) S) (valueWithZero S) := by
  have hb : BddAbove (insert (0 : ℝ) S) := by
    refine ⟨1, ?_⟩
    rintro x (rfl | hx)
    · exact zero_le_one
    · exact hS x hx
  exact isLUB_csSup ⟨0, mem_insert _ _⟩ hb

theorem valueWithZero_mem {S : Set ℝ} (hS : ∀ r ∈ S, r ≤ 1) :
    valueWithZero S ∈ Icc (0 : ℝ) 1 := by
  have H := valueWithZero_spec hS
  refine ⟨H.1 (mem_insert _ _), H.2 ?_⟩
  rintro x (rfl | hx)
  · exact zero_le_one
  · exact hS x hx

theorem valueWithZero_pos_iff {S : Set ℝ} (hS : ∀ r ∈ S, r ≤ 1) :
    0 < valueWithZero S ↔ ∃ r ∈ S, 0 < r := by
  have H := valueWithZero_spec hS
  constructor
  · intro h
    by_contra hn
    apply h.not_ge
    apply H.2
    rintro x (rfl | hx)
    · exact le_rfl
    · exact le_of_not_gt (fun hpos => hn ⟨x, hx, hpos⟩)
  · rintro ⟨x, hx, hpos⟩
    exact hpos.trans_le (H.1 (mem_insert_of_mem _ hx))

theorem valueWithZero_one {S : Set ℝ} (hS : ∀ r ∈ S, r ≤ 1) (h1 : 1 ∈ S) :
    valueWithZero S = 1 :=
  le_antisymm (valueWithZero_mem hS).2 ((valueWithZero_spec hS).1 (mem_insert_of_mem _ h1))

theorem polValue_mem (m : ℕ) (δ β : ℝ) : polValue m δ β ∈ Icc (0 : ℝ) 1 :=
  valueWithZero_mem (fun _ h => (polValues_mem h).2)

theorem lpValue_mem (m : ℕ) (δ β : ℝ) : lpValue m δ β ∈ Icc (0 : ℝ) 1 :=
  valueWithZero_mem (fun _ h => (lpValues_mem h).2)

theorem polValue_pos_iff (m : ℕ) (δ β : ℝ) :
    0 < polValue m δ β ↔ ∃ q o, PolFeasible m δ β q o := by
  unfold polValue
  rw [valueWithZero_pos_iff (S := polValues m δ β) (fun _ h => (polValues_mem h).2)]
  constructor
  · rintro ⟨_, ⟨q, o, hf, _⟩, _⟩
    exact ⟨q, o, hf⟩
  · rintro ⟨q, o, hf⟩
    exact ⟨gap q, ⟨q, o, hf, rfl⟩, hf.gap_mem.1⟩

theorem lpValue_pos_iff (m : ℕ) (δ β : ℝ) :
    0 < lpValue m δ β ↔ ∃ q o r, LPFeasible m δ β q o r ∧ 0 < r := by
  unfold lpValue
  rw [valueWithZero_pos_iff (S := lpValues m δ β) (fun _ h => (lpValues_mem h).2)]
  constructor
  · rintro ⟨r, ⟨q, o, hf⟩, hr⟩
    exact ⟨q, o, r, hf, hr⟩
  · rintro ⟨q, o, r, hf, hr⟩
    exact ⟨r, ⟨q, o, hf⟩, hr⟩

/-- In particular no default value for a supremum of an empty set is used. -/
theorem polValue_zero_iff (m : ℕ) (δ β : ℝ) :
    polValue m δ β = 0 ↔ ¬ ∃ q o, PolFeasible m δ β q o := by
  rw [← polValue_pos_iff, not_lt]
  exact ⟨fun e => e.le, fun h => le_antisymm h (polValue_mem m δ β).1⟩

theorem lpValue_zero_iff (m : ℕ) (δ β : ℝ) :
    lpValue m δ β = 0 ↔ ¬ ∃ q o r, LPFeasible m δ β q o r ∧ 0 < r := by
  rw [← lpValue_pos_iff, not_lt]
  exact ⟨fun e => e.le, fun h => le_antisymm h (lpValue_mem m δ β).1⟩

end PriceOfLocality
