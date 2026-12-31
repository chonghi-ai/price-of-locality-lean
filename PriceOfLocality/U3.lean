import PriceOfLocality.U3Gap

/-! Finite algebraic and gap parts of Theorem 6.4. The error bound (6.10)
and the integral estimate (6.13) are separate obligations. -/
noncomputable section
namespace PriceOfLocality.U3

open Polynomial

/-- Equations (6.11) (structural part), (6.12), (6.16) for the multiset from U2. -/
theorem finite_structure {N : ℕ} (hN : 1 ≤ N) {h D b : ℝ} (hh : 0 < h)
    (hD : 0 < D) (hb : 1 ≤ b) :
    let k := U2.tailLength N b D h
    let s := U2.coreZeros N k h
    let q := qPoly s b
    let o := oPoly s b
    (plusPoly s).natDegree = N+k ∧ (minusPoly s).natDegree = N+k ∧
    ((N+k:ℕ):ℝ) < N + 1/h * U2.threshold N b D ∧
    (∀ x : ℝ, 0 < gamma s x ∧ occ s (-x) = 1 - occ s x) ∧
    (∀ z ∈ s, occ s z = 0 ∧ occ s (-z) = 1) ∧
    Shape (2*(N+k)) q o ∧ (∀ t : ℝ, 0 < q.eval t ∧
      o.eval t / q.eval t = 1/2 - occ s (b*t)) ∧
    bandMax q = 1 ∧ gap q = bandMin q ∧
    bandMin q = 2 * (s.map (fun z => z^2)).prod /
      ((minusPoly s).eval b ^ 2 + (minusPoly s).eval (-b) ^ 2) ∧
    0 < gapProduct s b ∧ gapProduct s b ≤ bandMin q := by
  let k := U2.tailLength N b D h
  have hs : ∀ z ∈ U2.coreZeros N k h, 0 < z :=
    fun z hz => (U2.coreZ_positive hN k hh).trans_le (U2.coreZeros_lower hN k hh z hz)
  obtain ⟨hp, hm, hd, hS⟩ := core_products hN hh hD b
  have hb' := zero_le_one.trans hb
  exact ⟨hp, hm, hd, fun x => ⟨gamma_pos hs x, occ_symm hs x⟩,
    fun _ hz => occ_at_root hs hz, hS, fun t => ⟨qPoly_pos hs b t, centered_occupation hs b t⟩,
    (qPoly_extrema hs hb').2, gap_formula hs hb'⟩

/-- Zero-tail branch with a genuine gap strictly below one, a vanishing
individual rate and a strictly positive total rate at the same point. -/
theorem finite_example :
    let k := U2.tailLength 1 1 1 1
    let s := U2.coreZeros 1 k 1
    k = 0 ∧ Shape 2 (qPoly s 1) (oPoly s 1) ∧
    occ s 2 = 0 ∧ gamma s 2 = 16 ∧ (oPoly s 1).eval 1 = 2/5 ∧
    gap (qPoly s 1) = 4/5 ∧ gapProduct s 1 = 4/9 := by
  have hs : ∀ z ∈ ({2} : Multiset ℝ), 0 < z := by simp
  have hb : (0:ℝ) ≤ 1 := by norm_num
  dsimp only
  rw [U2.singleton_core.1, U2.singleton_core.2.1]
  refine ⟨rfl, by simpa using poly_shape hs 1, (occ_at_root hs (by simp : (2:ℝ) ∈ ({2} : Multiset ℝ))).1,
    ?_, ?_, ?_, ?_⟩
  · norm_num [gamma, plusPoly_eval, minusPoly_eval]
  · norm_num [oPoly_eval, gamma, imbalance, plusPoly_eval, minusPoly_eval]
  · rw [(gap_formula hs hb).1, (qPoly_extrema hs hb).1]
    norm_num [gamma, plusPoly_eval, minusPoly_eval]
  · norm_num [gapProduct]

/-- A positive tail and a repeated root. Multiplicity raises both the exact
amplitude degree and the range budget. -/
theorem repeated_example :
    let k := U2.tailLength 2 1 2 1
    let s := U2.coreZeros 2 k 1
    k = 1 ∧ (plusPoly s).natDegree = 3 ∧ (minusPoly s).natDegree = 3 ∧
      Shape 6 (qPoly s 1) (oPoly s 1) := by
  obtain ⟨hp, hm, _, hS⟩ := core_products (by decide : 1 ≤ 2) (by norm_num : (0:ℝ)<1)
    (by norm_num : (0:ℝ)<2) 1
  dsimp only
  rw [U2.repeated_core.1] at hp hm hS ⊢
  exact ⟨rfl, hp, hm, hS⟩

end PriceOfLocality.U3
