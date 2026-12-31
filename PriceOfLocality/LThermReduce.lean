import PriceOfLocality.LTherm

/-! Scalar substitutions in Theorem 5.5, including the zero positive part.
The final reduction below requests (5.13) only on the actual pump in the
strict branch. Its caller has to discharge that request. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Real Set

variable {δ κ β η ρ Y : ℝ} {m : ℕ} {q o : ℝ[X]}

theorem cut_alpha (hy : 0 ≤ Y) (hr : 1 ≤ ρ) (h5 : η < 5) :
    alpha Y ρ η = η / (6.23 * Y + 10.35 * ρ) := by
  have h : 0 < 6.23 * Y + 10.35 * ρ := by linarith
  exact min_eq_right ((div_le_iff₀ h).mpr (by linarith))

theorem thermalLog_eq (hy : 0 ≤ Y) (hs : 0 < cutS δ κ) (hb : 0 < β)
    (he : 0 < η) (h5 : η < 5) (hr : 1 ≤ ρ) (hrm : ρ ≤ (m:ℝ)) :
    thermalLog (log (β/m)) Y δ κ η ρ =
      max (log (alpha Y ρ η * ρ / ((m:ℝ) * (cutS δ κ / β)))) 0 := by
  have hm : 0 < (m:ℝ) := by linarith
  have hp : 0 < ρ := by linarith
  have ha : 0 < 6.23 * Y + 10.35 * ρ := by linarith
  rw [thermalLog, ← log_div (by positivity) (by positivity), cut_alpha hy hr h5]
  congr 2
  field_simp

/-- Equality at the cutoff is included in the branch which needs no
separation result. -/
theorem thermalLog_zero (hy : 0 ≤ Y) (hb : 0 < β) (hle : β ≤ cutS δ κ)
    (he : 0 < η) (h5 : η < 5) (hr : 1 ≤ ρ) (hrm : ρ ≤ (m:ℝ)) :
    thermalLog (log (β/m)) Y δ κ η ρ = 0 := by
  have hm : 1 ≤ (m:ℝ) := hr.trans hrm
  have hm' : 0 < (m:ℝ) := by linarith
  have hp : 0 < ρ := by linarith
  have hs := hb.trans_le hle
  have hα : 0 < alpha Y ρ η := by unfold alpha; exact lt_min (by norm_num) (by positivity)
  rw [thermalLog_eq hy hs hb he h5 hr hrm]
  apply max_eq_right
  apply log_nonpos (by positivity)
  rw [div_le_one (by positivity)]
  calc
    _ ≤ ρ := mul_le_of_le_one_left hp.le
      ((min_le_left _ _).trans (by norm_num : (1:ℝ)/2 ≤ 1))
    _ ≤ m := hrm
    _ ≤ _ := le_mul_of_one_le_right hm'.le ((one_le_div hb).mpr hle)

theorem thermal_reduce {μ : ℝ → ℝ}
    (hf : PolFeasible m δ β q o) (hn : bandMax q = 1)
    (hd : 0 < δ) (hk : 0 < κ) (hp : (1+κ)*δ < 1/2) (hb : 0 < β)
    (he : 0 < η) (hl : η < cutL δ κ) (h5 : η < 5)
    (hr : 1 ≤ ρ) (hrm : ρ ≤ (m:ℝ))
    (applySep :
      let B := pump q o
      let a := cutS δ κ / β
      let ε := cutEps δ κ
      1 ≤ m → B.natDegree ≤ m → (∀ t ∈ band, 0 ≤ B.eval t ∧ B.eval t ≤ 1) →
      0 < B.eval 0 → 0 < a → a < 1 → 0 < ε → ε < 1 →
      (∀ t ∈ Icc a 1, 0 < B.eval (-t) ∧ B.eval t ≤ ε * B.eval (-t)) →
      0 < ρ → η < log (1 / ε) →
      μ (ε * exp η) / π^2 * (max (log (alpha (height B) ρ η * ρ / ((m:ℝ) * a))) 0)^2 ≤
        height B + ρ) :
    cutCost μ δ κ η * (thermalLog (log (β/m)) (thermalY q) δ κ η ρ)^2 ≤ thermalY q + ρ ∧
    thermalY q - log 2 ≤ log (1 / gap q) := by
  refine ⟨?_,thermal_gap hf hn⟩
  have hy := thermalY_pos hf hn
  rcases le_or_gt β (cutS δ κ) with h | h
  · rw [thermalLog_zero hy.le hb h he h5 hr hrm, sq, zero_mul, mul_zero]
    linarith
  · obtain ⟨hlo,hhi⟩ := cutEps_mem hd hk.le hp
    have hs := cutS_pos hd hk hp
    have hm : 1 ≤ m := by exact_mod_cast hr.trans hrm
    have hB := applySep hm hf.pump_degree
      (fun _ ht => ⟨(hf.pump_unit hn ht).1,
        (hf.pump_unit hn ht).2.1.trans (hf.pump_unit hn ht).2.2⟩)
      hf.pump_pos_zero (div_pos hs hb) ((div_lt_one hb).mpr h) hlo hhi
      (fun _ ht => (thermal_ratio hf hd hk hp hb ht).2.2) (by linarith) hl
    rw [pump_height hf] at hB
    rw [cutCost, thermalLog_eq hy.le hs hb he h5 hr hrm]
    exact hB

end PriceOfLocality.Lower
