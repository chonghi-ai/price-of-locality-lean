import PriceOfLocality.Batch01
import Mathlib.Tactic.Ring

/-! A nonconstant feasible denominator with exact relative gap one half. -/

noncomputable section
namespace PriceOfLocality

open Set Polynomial

def witnessQ : Polynomial ℝ := C (1 / 2 : ℝ) * (1 + X ^ 2)
def witnessO : Polynomial ℝ := C (1 / 4 : ℝ) * X

theorem witnessQ_eval (t : ℝ) : witnessQ.eval t = (1 + t ^ 2) / 2 := by
  simp [witnessQ]
  ring

theorem witnessO_eval (t : ℝ) : witnessO.eval t = t / 4 := by
  simp [witnessO]
  ring

/-- A sufficient upper bound comes from exp t ≤ 1 + 2t and exp (-t) ≥ 1 - t. -/
theorem witness_target_bounds {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ Real.tanh t ∧ Real.tanh t ≤ (1 + t) / 2 := by
  have hpos := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
  rw [Real.tanh_eq]
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.exp_monotone (by linarith))) hpos.le
  · rw [div_le_iff₀ hpos]
    have hp := (abs_le.mp (Real.abs_exp_sub_one_le (x := t)
      (by rwa [abs_of_nonneg ht]))).2
    rw [abs_of_nonneg ht] at hp
    have hm := Real.add_one_le_exp (-t)
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 3 + t by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2 - t by linarith)]

theorem witness_error_nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |(t / 4) / ((1 + t ^ 2) / 2) - (1 / 2 : ℝ) * Real.tanh t| ≤ 1 / 4 := by
  have hq : 0 < (1 + t ^ 2) / 2 := by linarith [sq_nonneg t]
  have hlo : t / 4 ≤ (t / 4) / ((1 + t ^ 2) / 2) := by
    rw [le_div_iff₀ hq]
    exact mul_le_of_le_one_right (by linarith)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + t by linarith)])
  have hhi : (t / 4) / ((1 + t ^ 2) / 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ hq]
    linarith [sq_nonneg (1 - t)]
  obtain ⟨hl, hh⟩ := witness_target_bounds ht hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem witness_feasible : PolFeasible 2 (1 / 4) 1 witnessQ witnessO := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
      (by simp))
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro t
    rw [witnessQ_eval, witnessQ_eval, neg_sq]
  · intro t
    rw [witnessO_eval, witnessO_eval, neg_div]
  · intro t ht
    rw [witnessO_eval, witnessQ_eval]
    exact abs_le.mpr ⟨by linarith [sq_nonneg (t + 1), sq_nonneg t],
      by linarith [sq_nonneg (t - 1), sq_nonneg t]⟩
  · intro t _
    rw [witnessQ_eval]
    linarith [sq_nonneg t]
  · intro t ht
    rw [witnessO_eval, witnessQ_eval, target, one_mul]
    rcases le_total 0 t with h | h
    · exact witness_error_nonneg h ht.2
    · have hl : -1 ≤ t := ht.1
      have hb := witness_error_nonneg (neg_nonneg.mpr h) (show -t ≤ 1 by linarith)
      rw [neg_sq, Real.tanh_neg, neg_div, neg_div, mul_neg, neg_sub_neg, abs_sub_comm] at hb
      exact hb

theorem witness_nonconstant : witnessQ.eval 0 ≠ witnessQ.eval 1 := by
  norm_num [witnessQ_eval]

theorem witness_min : bandMin witnessQ = 1 / 2 := by
  apply (bandMin_spec witnessQ).unique
  refine ⟨⟨0, zero_mem_band, by norm_num [witnessQ_eval]⟩, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  change 1 / 2 ≤ witnessQ.eval t
  rw [witnessQ_eval]
  linarith [sq_nonneg t]

theorem witness_max : bandMax witnessQ = 1 := by
  apply (bandMax_spec witnessQ).unique
  refine ⟨⟨1, by norm_num [band], by norm_num [witnessQ_eval]⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change witnessQ.eval t ≤ 1
  rw [witnessQ_eval]
  have hp : 0 ≤ 1 + t := by linarith [show -1 ≤ t from ht.1]
  linarith [mul_nonneg (sub_nonneg.mpr ht.2) hp]

theorem witness_gap : gap witnessQ = 1 / 2 := by
  rw [gap, witness_min, witness_max, div_one]

end PriceOfLocality
