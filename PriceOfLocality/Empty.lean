import PriceOfLocality.Batch01
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! A genuine empty feasible class at m = 1, δ = 1/10, β = 4. -/

namespace PriceOfLocality

open Polynomial

/-- The degree and parity bounds force a constant denominator and a linear
numerator through the origin. The amplitude bound at 1 then contradicts
the accuracy constraint at 1/2. -/
theorem empty_pol_example : ¬ ∃ q o, PolFeasible 1 (1/10) 4 q o := by
  rintro ⟨q, o, h⟩
  have h1 : (1 : ℝ) ∈ band := by norm_num [band]
  have hh : (1 / 2 : ℝ) ∈ band := by norm_num [band]
  have eqQ : q.eval (1 / 2) = q.eval 1 := by
    have he := h.evenQ 1
    obtain ⟨a, b, eq⟩ := exists_eq_X_add_C_of_natDegree_le_one h.degQ
    rw [eq] at he ⊢
    simp only [eval_add, eval_mul, eval_C, eval_X] at he ⊢
    linarith only [he]
  have eqO : o.eval (1 / 2) = o.eval 1 / 2 := by
    have ho := h.oddO 0
    obtain ⟨a, b, eq⟩ := exists_eq_X_add_C_of_natDegree_le_one h.degO
    rw [eq] at ho ⊢
    simp only [eval_add, eval_mul, eval_C, eval_X] at ho ⊢
    linarith only [ho]
  have hquot : o.eval (1 / 2) / q.eval (1 / 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (h.positive _ hh), eqQ, eqO]
    linarith only [(abs_le.mp (h.amplitude _ h1)).2]
  have ht : (7 / 10 : ℝ) < Real.tanh 2 := by
    have hp := Real.add_one_le_exp 2
    have hm : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      linarith only [hp]
    rw [Real.tanh_eq, lt_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))]
    linarith only [hp, hm]
  have ha := (abs_le.mp (h.accuracy _ hh)).1
  rw [target, show (4 : ℝ) * (1 / 2) = 2 by norm_num] at ha
  linarith only [ha, ht, hquot]

end PriceOfLocality
