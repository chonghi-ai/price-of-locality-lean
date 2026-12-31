import PriceOfLocality.Values
import Mathlib.Tactic.Linarith

/-!
# Batch 01. A shared constant witness for the two feasibility problems.

All estimates are analytic on the full interval. No finite sample or optimizer
is used. The two witnesses are checked separately in their own definitions.
-/

noncomputable section
namespace PriceOfLocality

open Set Polynomial

theorem target_abs {β t : ℝ} (hb : 0 < β) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(1/2 : ℝ) * Real.tanh (β * t)| ≤ (1/2 : ℝ) * Real.tanh β := by
  have mono : Monotone Real.tanh := by
    intro x y h
    rw [Real.tanh_eq, Real.tanh_eq, div_le_div_iff₀
      (add_pos (Real.exp_pos _) (Real.exp_pos _)) (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    have hxy := Real.exp_monotone (show x + -y ≤ y + -x by linarith)
    rw [Real.exp_add, Real.exp_add] at hxy
    linarith
  have hbt : -β ≤ β * t := by simpa using mul_le_mul_of_nonneg_left ht.1 hb.le
  have htb : β * t ≤ β := by simpa using mul_le_mul_of_nonneg_left ht.2 hb.le
  rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, mono htb⟩) (by norm_num)
  rw [← Real.tanh_neg]
  exact mono hbt

theorem quarter_bound : (1/2 : ℝ) * Real.tanh (1/4 : ℝ) ≤ 1/4 := by
  have hp := (abs_le.mp (Real.abs_exp_sub_one_le (x := (1/4 : ℝ)) (by norm_num))).2
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at hp
  have hm := Real.add_one_le_exp (-(1/4 : ℝ))
  have h : Real.tanh (1/4 : ℝ) ≤ 1/2 := by
    rw [Real.tanh_eq, div_le_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    linarith
  linarith

theorem constant_shape (m : ℕ) : Shape m 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

theorem constant_pol (m : ℕ) {δ β : ℝ} (hb : 0 < β)
    (hδ : (1 / 2 : ℝ) * Real.tanh β ≤ δ) : PolFeasible m δ β 1 0 := by
  refine ⟨constant_shape m, ?_, ?_⟩
  · intro t _
    simp
  · intro t ht
    simpa [target] using (target_abs hb ht).trans hδ

theorem constant_lp (m : ℕ) {δ β : ℝ} (hb : 0 < β)
    (hδ : (1 / 2 : ℝ) * Real.tanh β ≤ δ) : LPFeasible m δ β 1 0 1 := by
  refine ⟨constant_shape m, zero_le_one, ?_, ?_, ?_⟩
  · intro t _
    simp
  · intro t _
    simp
  · intro t ht
    simpa [target] using (target_abs hb ht).trans hδ

theorem constant_gap : gap (1 : Polynomial ℝ) = 1 := by
  obtain ⟨x, _, hx⟩ := (bandMin_spec (1 : Polynomial ℝ)).1
  obtain ⟨y, _, hy⟩ := (bandMax_spec (1 : Polynomial ℝ)).1
  unfold gap
  rw [← hx, ← hy]
  simp

theorem constant_attains (m : ℕ) {δ β : ℝ} (hb : 0 < β)
    (hδ : (1 / 2 : ℝ) * Real.tanh β ≤ δ) :
    1 ∈ polValues m δ β ∧ 1 ∈ lpValues m δ β :=
  ⟨⟨1, 0, constant_pol m hb hδ, constant_gap.symm⟩, ⟨1, 0, constant_lp m hb hδ⟩⟩

theorem constant_values (m : ℕ) {δ β : ℝ} (hb : 0 < β)
    (hδ : (1 / 2 : ℝ) * Real.tanh β ≤ δ) :
    polValue m δ β = 1 ∧ lpValue m δ β = 1 := by
  obtain ⟨hp, hl⟩ := constant_attains m hb hδ
  exact ⟨valueWithZero_one (fun _ h => (polValues_mem h).2) hp,
         valueWithZero_one (fun _ h => (lpValues_mem h).2) hl⟩

/-- A single witness including the parameter restrictions of Theorem 2.1. -/
theorem quarter_example :
    1 ≤ (1 : ℕ) ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 / 2 ∧
    PolFeasible 1 (1 / 4) (1 / 4) 1 0 ∧ LPFeasible 1 (1 / 4) (1 / 4) 1 0 1 ∧
    polValue 1 (1 / 4) (1 / 4) = 1 ∧ lpValue 1 (1 / 4) (1 / 4) = 1 := by
  have hb : 0 < (1 / 4 : ℝ) := by norm_num
  exact ⟨le_rfl, hb, by norm_num, constant_pol 1 hb quarter_bound,
    constant_lp 1 hb quarter_bound, constant_values 1 hb quarter_bound⟩

end PriceOfLocality
