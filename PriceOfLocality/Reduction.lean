import PriceOfLocality.Batch01

/-!
# From (2.4) to (4.4) and back

All statements here are on the real interval. Neither compactness of the
coefficient set nor a hypothesis that an optimum is attained is used.
-/

noncomputable section
namespace PriceOfLocality

open Polynomial Set

variable {m : ℕ} {δ β r : ℝ} {q o : Polynomial ℝ}

/-- Divide both polynomials by the same maximum, that of the denominator q. -/
def byMax (q p : Polynomial ℝ) : Polynomial ℝ := C (bandMax q)⁻¹ * p

theorem eval_byMax (q p : Polynomial ℝ) (t : ℝ) :
    (byMax q p).eval t = p.eval t / bandMax q := by
  rw [byMax, eval_mul, eval_C, div_eq_mul_inv, mul_comm]

theorem byMax_extrema (h : 0 < bandMax q) :
    bandMax (byMax q q) = 1 ∧ bandMin (byMax q q) = gap q := by
  constructor
  · apply (bandMax_spec _).unique
    constructor
    · obtain ⟨x, hx, hxe⟩ := (bandMax_spec q).1
      refine ⟨x, hx, ?_⟩
      dsimp only at hxe ⊢
      rw [eval_byMax, hxe, div_self h.ne']
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [eval_byMax, div_le_one h]
      exact (bandMax_spec q).2 ⟨x, hx, rfl⟩
  · apply (bandMin_spec _).unique
    constructor
    · obtain ⟨x, hx, hxe⟩ := (bandMin_spec q).1
      refine ⟨x, hx, ?_⟩
      dsimp only at hxe ⊢
      rw [eval_byMax, hxe, gap]
    · rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [eval_byMax, gap]
      exact div_le_div_of_nonneg_right ((bandMin_spec q).2 ⟨x, hx, rfl⟩) h.le

/-- Normalized representative in the sense of (5.15), with exactly the same gap. -/
theorem PolFeasible.normalize (hf : PolFeasible m δ β q o) :
    PolFeasible m δ β (byMax q q) (byMax q o) ∧
    bandMax (byMax q q) = 1 ∧ bandMin (byMax q q) = gap q ∧
    gap (byMax q q) = gap q := by
  have h := (extrema_pos hf.positive).2.2
  obtain ⟨hmax, hmin⟩ := byMax_extrema h
  refine ⟨⟨⟨(natDegree_C_mul_le _ q).trans hf.degQ, (natDegree_C_mul_le _ o).trans hf.degO,
    ?_, ?_, ?_⟩, ?_, ?_⟩, hmax, hmin, ?_⟩
  · intro t
    rw [eval_byMax, eval_byMax, hf.evenQ]
  · intro t
    rw [eval_byMax, eval_byMax, hf.oddO, neg_div]
  · intro t ht
    rw [eval_byMax, eval_byMax, abs_div, abs_of_pos h, div_right_comm (q.eval t)]
    exact div_le_div_of_nonneg_right (hf.amplitude t ht) h.le
  · intro t ht
    rw [eval_byMax]
    exact div_pos (hf.positive t ht) h
  · intro t ht
    rw [eval_byMax, eval_byMax, div_div_div_cancel_right₀ h.ne']
    exact hf.accuracy t ht
  · rw [gap, hmax, div_one, hmin]

/-- The normalized parametrization describes exactly the original raw gaps. -/
theorem polValues_normalized_iff (m : ℕ) (δ β r : ℝ) :
    r ∈ polValues m δ β ↔
      ∃ q o, PolFeasible m δ β q o ∧ bandMax q = 1 ∧ r = bandMin q := by
  constructor
  · rintro ⟨q, o, hf, rfl⟩
    obtain ⟨hn, hm, he, _⟩ := hf.normalize
    exact ⟨_, _, hn, hm, he.symm⟩
  · rintro ⟨q, o, hf, hm, rfl⟩
    exact ⟨q, o, hf, by rw [gap, hm, div_one]⟩

theorem residual_iff {a b g d : ℝ} (hb : 0 < b) :
    |a - g * b| ≤ d * b ↔ |a / b - g| ≤ d := by
  rw [← div_le_iff₀ hb, ← abs_of_pos hb, ← abs_div, abs_of_pos hb, sub_div,
      mul_div_cancel_right₀ _ hb.ne']

/-- A normalized pair realizes its minimum in the closed LP. -/
theorem PolFeasible.toLP_of_max_one (hf : PolFeasible m δ β q o) (hm : bandMax q = 1) :
    LPFeasible m δ β q o (bandMin q) := by
  refine ⟨hf.toShape, (extrema_pos hf.positive).1.le, ?_, ?_, ?_⟩
  · exact fun t ht => (bandMin_spec q).2 ⟨t, ht, rfl⟩
  · intro t ht
    exact ((bandMax_spec q).2 ⟨t, ht, rfl⟩).trans hm.le
  · intro t ht
    exact (residual_iff (hf.positive t ht)).2 (hf.accuracy t ht)

theorem PolFeasible.toLP (hf : PolFeasible m δ β q o) :
    LPFeasible m δ β (byMax q q) (byMax q o) (gap q) := by
  obtain ⟨hn, hm, he, _⟩ := hf.normalize
  rw [← he]
  exact hn.toLP_of_max_one hm

/-- At a strictly positive floor the same q,o solve the quotient problem. -/
theorem LPFeasible.toPol (hf : LPFeasible m δ β q o r) (hr : 0 < r) :
    PolFeasible m δ β q o := by
  have hq : ∀ t ∈ band, 0 < q.eval t := fun t ht => hr.trans_le (hf.lower t ht)
  exact ⟨hf.toShape, hq, fun t ht => (residual_iff (hq t ht)).1 (hf.residual t ht)⟩

theorem LPFeasible.le_gap (hf : LPFeasible m δ β q o r) (hr : 0 < r) :
    r ≤ gap q := by
  have hm : bandMax q ≤ 1 := by
    obtain ⟨t, ht, he⟩ := (bandMax_spec q).1
    exact he ▸ hf.upper t ht
  have hn : r ≤ bandMin q := by
    obtain ⟨t, ht, he⟩ := (bandMin_spec q).1
    exact he ▸ hf.lower t ht
  apply (le_div_iff₀ (extrema_pos (hf.toPol hr).positive).2.2).2
  exact (mul_le_of_le_one_right hr.le hm).trans hn

theorem positive_feasible_iff (m : ℕ) (δ β : ℝ) :
    (∃ q o, PolFeasible m δ β q o) ↔ ∃ q o r, LPFeasible m δ β q o r ∧ 0 < r := by
  constructor
  · rintro ⟨q, o, hf⟩
    exact ⟨_, _, _, hf.toLP, hf.gap_mem.1⟩
  · rintro ⟨q, o, r, hf, hr⟩
    exact ⟨q, o, hf.toPol hr⟩

theorem polValue_le_lpValue (m : ℕ) (δ β : ℝ) : polValue m δ β ≤ lpValue m δ β := by
  have hp := valueWithZero_spec (S := polValues m δ β) (fun _ h => (polValues_mem h).2)
  have hl := valueWithZero_spec (S := lpValues m δ β) (fun _ h => (lpValues_mem h).2)
  apply hp.2
  rintro r (rfl | ⟨q, o, hf, rfl⟩)
  · exact (lpValue_mem m δ β).1
  · exact hl.1 (mem_insert_of_mem _ ⟨_, _, hf.toLP⟩)

theorem lpValue_le_polValue (m : ℕ) (δ β : ℝ) : lpValue m δ β ≤ polValue m δ β := by
  have hp := valueWithZero_spec (S := polValues m δ β) (fun _ h => (polValues_mem h).2)
  have hl := valueWithZero_spec (S := lpValues m δ β) (fun _ h => (lpValues_mem h).2)
  apply hl.2
  rintro r (rfl | ⟨q, o, hf⟩)
  · exact (polValue_mem m δ β).1
  · rcases hf.nonneg.eq_or_lt with he | hr
    · exact he.ge.trans (polValue_mem m δ β).1
    · exact (hf.le_gap hr).trans (hp.1 (mem_insert_of_mem _ ⟨q, o, hf.toPol hr, rfl⟩))

/-- The polynomial part of Theorem 4.3, including empty positive feasible sets. -/
theorem polValue_eq_lpValue (m : ℕ) (δ β : ℝ) : polValue m δ β = lpValue m δ β :=
  le_antisymm (polValue_le_lpValue m δ β) (lpValue_le_polValue m δ β)

theorem zero_values_iff (m : ℕ) (δ β : ℝ) :
    polValue m δ β = 0 ↔ lpValue m δ β = 0 := by
  rw [polValue_eq_lpValue]

end PriceOfLocality
