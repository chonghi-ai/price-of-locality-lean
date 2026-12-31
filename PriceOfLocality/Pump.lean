import PriceOfLocality.Batch01
import Mathlib.Tactic.Ring

/-! The polynomial identities and bounds in (2.5) and (5.15). -/

noncomputable section
namespace PriceOfLocality
open Polynomial

variable {m : ℕ} {δ β : ℝ} {q o : Polynomial ℝ}

def pump (q o : Polynomial ℝ) : Polynomial ℝ := C (1 / 2 : ℝ) * q - o

theorem pump_eval (q o : Polynomial ℝ) (t : ℝ) :
    (pump q o).eval t = q.eval t / 2 - o.eval t := by
  rw [pump, eval_sub, eval_mul, eval_C]
  ring

theorem Shape.pump_degree (h : Shape m q o) : (pump q o).natDegree ≤ m :=
  (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ q).trans h.degQ) h.degO)

theorem Shape.pump_reflect (h : Shape m q o) (t : ℝ) :
    (pump q o).eval (-t) = q.eval t / 2 + o.eval t := by
  rw [pump_eval, h.evenQ, h.oddO, sub_neg_eq_add]

theorem Shape.pump_sum (h : Shape m q o) (t : ℝ) :
    (pump q o).eval t + (pump q o).eval (-t) = q.eval t := by
  rw [pump_eval, h.pump_reflect]
  ring

theorem Shape.pump_zero (h : Shape m q o) :
    (pump q o).eval 0 = q.eval 0 / 2 := by
  have he := h.pump_sum 0
  rw [neg_zero] at he
  linarith

theorem Shape.pump_bounds (h : Shape m q o) {t : ℝ} (ht : t ∈ band) :
    0 ≤ (pump q o).eval t ∧ (pump q o).eval t ≤ q.eval t := by
  obtain ⟨hl, hu⟩ := abs_le.mp (h.amplitude t ht)
  rw [pump_eval]
  constructor <;> linarith

theorem PolFeasible.pump_pos_zero (h : PolFeasible m δ β q o) :
    0 < (pump q o).eval 0 := by
  rw [h.pump_zero]
  exact half_pos (h.positive 0 zero_mem_band)

theorem PolFeasible.pump_unit (h : PolFeasible m δ β q o) (hm : bandMax q = 1)
    {t : ℝ} (ht : t ∈ band) :
    0 ≤ (pump q o).eval t ∧ (pump q o).eval t ≤ q.eval t ∧ q.eval t ≤ 1 := by
  have hb := h.pump_bounds ht
  exact ⟨hb.1, hb.2, ((bandMax_spec q).2 ⟨t, ht, rfl⟩).trans hm.le⟩

/-- The occupation is measured against 1/2 - g, with the same error budget. -/
theorem PolFeasible.pump_accuracy (h : PolFeasible m δ β q o) {t : ℝ} (ht : t ∈ band) :
    |(pump q o).eval t / q.eval t - (1 / 2 - target β t)| ≤ δ := by
  have hx : q.eval t / 2 / q.eval t = 1 / 2 := by
    rw [div_right_comm, div_self (h.positive t ht).ne']
  rw [pump_eval, sub_div, hx, sub_sub_sub_cancel_left, abs_sub_comm]
  exact h.accuracy t ht

end PriceOfLocality
