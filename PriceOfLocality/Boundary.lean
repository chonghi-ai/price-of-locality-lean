import PriceOfLocality.Batch02

/-! The zero-floor boundary of (4.4) can contain nonzero denominator polynomials
that vanish at some interior points. This does not assert a zero optimum. -/

namespace PriceOfLocality

open Polynomial

theorem local_zero_lp :
    LPFeasible 2 (1 / 4) (1 / 4) (X ^ 2) 0 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, le_rfl, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro t
    simp
  · intro t
    simp
  · intro t _
    simpa using (div_nonneg (sq_nonneg t) (by norm_num : (0 : ℝ) ≤ 2))
  · intro t _
    simpa using sq_nonneg t
  · intro t ht
    rw [eval_pow, eval_X]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  · intro t ht
    have h : |target (1 / 4) t| ≤ 1 / 4 :=
      (target_abs (by norm_num : (0 : ℝ) < 1 / 4) ht).trans quarter_bound
    rw [eval_zero, zero_sub, abs_neg, abs_mul, eval_pow, eval_X, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg t)

theorem local_zero_boundary :
    LPFeasible 2 (1 / 4) (1 / 4) (X ^ 2) 0 0 ∧
    (X ^ 2 : Polynomial ℝ).eval 0 = 0 ∧
    (X ^ 2 : Polynomial ℝ).eval 1 = 1 ∧
    ¬ PolFeasible 2 (1 / 4) (1 / 4) (X ^ 2) 0 := by
  refine ⟨local_zero_lp, by simp, by simp, ?_⟩
  intro h
  simpa using h.positive 0 zero_mem_band

end PriceOfLocality
