import PriceOfLocality.U3CostGrid

/-! The midpoint comparison used for the finite constant in (6.13). -/
noncomputable section
namespace PriceOfLocality.U3
open Real Finset intervalIntegral

def logWeight (y : ℝ) := log (1 + exp y)

theorem logWeight_continuous : Continuous logWeight :=
  (continuous_const.add continuous_exp).log (fun _ => by dsimp; positivity)

theorem logWeight_nonneg (y : ℝ) : 0 ≤ logWeight y :=
  log_nonneg (le_add_of_nonneg_right (exp_pos _).le)

theorem logWeight_add (y : ℝ) : logWeight y = y + logWeight (-y) := by
  have he : 1 + exp y = exp y * (1 + exp (-y)) := by
    rw [mul_add, ← exp_add, add_neg_cancel,exp_zero,mul_one,add_comm]
  rw [logWeight,he,log_mul (exp_pos y).ne' (by positivity),log_exp,logWeight]

theorem logWeight_mid (y t : ℝ) :
    2 * logWeight y ≤ logWeight (y-t) + logWeight (y+t) := by
  unfold logWeight
  rw [two_mul, ← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
  apply log_le_log (by positivity)
  have h₁ : 2 * exp y ≤ exp (y-t) + exp (y+t) := by
    rw [sub_eq_add_neg, exp_add, exp_add, ← mul_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp t, add_one_le_exp (-t)])
      (exp_pos _).le
  have h₂ : exp (y-t) * exp (y+t) = exp y * exp y := by
    rw [← exp_add, ← exp_add, sub_add_add_cancel]
  linarith only [h₁,h₂]

theorem logWeight_interval (y : ℝ) {h : ℝ} (hh : 0 < h) :
    h * logWeight y ≤ ∫ t in y-h/2..y+h/2, logWeight t := by
  have ha : Continuous (fun t => logWeight (y-t)) :=
    logWeight_continuous.comp (continuous_const.sub continuous_id)
  have hb : Continuous (fun t => logWeight (y+t)) :=
    logWeight_continuous.comp (continuous_const.add continuous_id)
  have hc : (∫ _t in (0:ℝ)..h/2, 2 * logWeight y) ≤
      ∫ t in (0:ℝ)..h/2, logWeight (y-t) + logWeight (y+t) :=
    integral_mono_on (by positivity) (continuous_const.intervalIntegrable _ _)
      ((ha.add hb).intervalIntegrable _ _) (fun t _ => logWeight_mid y t)
  rw [integral_const, smul_eq_mul,
    intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    integral_comp_sub_left, integral_comp_add_left,sub_zero,sub_zero,add_zero,
    integral_add_adjacent_intervals (logWeight_continuous.intervalIntegrable _ _)
      (logWeight_continuous.intervalIntegrable _ _)] at hc
  linarith only [hc]

theorem logWeight_grid (L : ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) :
    h * (∑ j ∈ range k, logWeight (L-(j:ℝ)*h)) ≤
      ∫ t in L-(k:ℝ)*h+h/2..L+h/2, logWeight t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ,mul_add,add_comm (h * ∑ j ∈ range k, _)]
    have hf := logWeight_interval (L-(k:ℝ)*h) hh
    rw [show L-(k:ℝ)*h-h/2 = L-((k:ℝ)+1)*h+h/2 by ring] at hf
    refine (add_le_add hf ih).trans_eq ?_
    exact integral_add_adjacent_intervals (logWeight_continuous.intervalIntegrable _ _)
      (logWeight_continuous.intervalIntegrable _ _)

end PriceOfLocality.U3
