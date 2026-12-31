import PriceOfLocality.Reduction
import PriceOfLocality.Pump
import PriceOfLocality.Monotone
import PriceOfLocality.Positive
import PriceOfLocality.Empty

/-! Batch 02. Consequences of the interval reduction and tests of its two branches. -/
noncomputable section
namespace PriceOfLocality

open Set Polynomial

/-- Any strictly positive LP floor can be retained at max q = 1. -/
theorem LPFeasible.normalize {m : ℕ} {δ β r : ℝ} {q o : Polynomial ℝ}
    (hf : LPFeasible m δ β q o r) (hr : 0 < r) :
    LPFeasible m δ β (byMax q q) (byMax q o) r ∧ bandMax (byMax q q) = 1 := by
  have hp := hf.toPol hr
  have hn := hp.toLP
  exact ⟨⟨hn.toShape, hr.le, fun t ht => (hf.le_gap hr).trans (hn.lower t ht),
    hn.upper, hn.residual⟩, hp.normalize.2.1⟩

/-- Proposition 4.5 at the LP value, allowing simultaneous changes in all three parameters. -/
theorem lpValue_mono {m m' : ℕ} {δ δ' β β' : ℝ}
    (hm : m ≤ m') (hd : δ ≤ δ') (hb : 0 < β') (hle : β' ≤ β) :
    lpValue m δ β ≤ lpValue m' δ' β' := by
  rw [← polValue_eq_lpValue, ← polValue_eq_lpValue]
  exact (polValue_mono_range hm δ β).trans ((polValue_mono_tolerance m' hd β).trans
    (polValue_antitone_beta m' δ' hb hle))

/-- An attained positive lower bound, without asserting optimality of the witness. -/
theorem witness_at_half :
    PolFeasible 2 (1 / 4) 1 witnessQ witnessO ∧
    LPFeasible 2 (1 / 4) 1 witnessQ witnessO (1 / 2) ∧
    gap witnessQ = 1 / 2 ∧ 1 / 2 ≤ polValue 2 (1 / 4) 1 ∧ 1 / 2 ≤ lpValue 2 (1 / 4) 1 := by
  have he := witness_feasible.toLP_of_max_one witness_max
  rw [witness_min] at he
  have h₁ := valueWithZero_spec (S := polValues 2 (1 / 4) 1) (fun _ h => (polValues_mem h).2)
  have h₂ := valueWithZero_spec (S := lpValues 2 (1 / 4) 1) (fun _ h => (lpValues_mem h).2)
  exact ⟨witness_feasible, he, witness_gap,
    h₁.1 (mem_insert_of_mem _ ⟨_, _, witness_feasible, witness_gap.symm⟩),
    h₂.1 (mem_insert_of_mem _ ⟨_, _, he⟩)⟩

/-- The inserted zero changes the raw polynomial set, and the LP has only floor zero. -/
theorem empty_classes :
    polValues 1 (1 / 10) 4 = ∅ ∧ lpValues 1 (1 / 10) 4 = {0} := by
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨q, o, h, _⟩
    exact empty_pol_example ⟨q, o, h⟩
  · ext r
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, o, hf⟩
      rcases hf.nonneg.eq_or_lt with he | hr
      · exact he.symm
      · exact (empty_pol_example ⟨q, o, hf.toPol hr⟩).elim
    · rintro rfl
      exact lpValues_zero _ _ _

theorem empty_values :
    polValue 1 (1 / 10) 4 = 0 ∧ lpValue 1 (1 / 10) 4 = 0 := by
  have hp := (polValue_zero_iff 1 (1 / 10) 4).2 empty_pol_example
  exact ⟨hp, (zero_values_iff _ _ _).1 hp⟩

end PriceOfLocality
