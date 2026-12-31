import PriceOfLocality.Batch04
import Mathlib.Analysis.Real.Pi.Bounds

/-! Scalar estimates in (6.17). We use the logistic difference directly. -/
noncomputable section
namespace PriceOfLocality
open Real Set Polynomial

def cubicCoeff : ℝ := π^2 / 36

theorem cubicCoeff_bounds : 0 ≤ cubicCoeff ∧ cubicCoeff ≤ 1/3 := by
  unfold cubicCoeff
  exact ⟨by positivity, by nlinarith [pi_lt_d2,pi_pos]⟩

theorem scale_exp_one : (5:ℝ)/2 ≤ exp 1 := by
  have h : (9:ℝ)/8 ≤ exp (1/8) := by linarith [add_one_le_exp (1/8)]
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) h 8
  rw [← exp_nat_mul, show ((8:ℕ):ℝ)*(1/8) = 1 by norm_num] at h'
  exact le_trans (by norm_num) h'

theorem scale_cubic_exp {s : ℝ} (hs : 0 ≤ s) :
    2 * cubicCoeff * s^3 ≤ exp s := by
  have hx : s/3 ≤ exp (s/3-1) := by linarith [add_one_le_exp (s/3-1)]
  have h₃ := pow_le_pow_left₀ (by positivity) hx 3
  have h₁ : 54 * cubicCoeff ≤ exp 1 ^ 3 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) scale_exp_one 3
    unfold cubicCoeff
    nlinarith [pi_lt_d2,pi_pos]
  calc
    _ = 54 * cubicCoeff * (s/3)^3 := by ring
    _ ≤ exp 1 ^ 3 * exp (s/3-1)^3 :=
      mul_le_mul h₁ h₃ (by positivity) (by positivity)
    _ = exp s := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring

theorem scale_square_exp {y : ℝ} (hy : 0 ≤ y) : y^2 ≤ exp y := by
  have h : y/2 ≤ exp (y/2-1) := by linarith [add_one_le_exp (y/2-1)]
  have h' : y ≤ exp (y/2) := by
    calc
      _ = 2 * (y/2) := by ring
      _ ≤ exp 1 * exp (y/2-1) :=
        mul_le_mul (by linarith [scale_exp_one]) h (by positivity) (exp_pos _).le
      _ = exp (y/2) := by rw [← exp_add]; congr 1; ring
  have he := pow_le_pow_left₀ hy h' 2
  rwa [← exp_nat_mul, show ((2:ℕ):ℝ)*(y/2) = y by push_cast; ring] at he

theorem half_tanh_logistic (x : ℝ) :
    1/2 - 1/2 * tanh x = 1 / (1 + exp (2*x)) := by
  rw [tanh_eq,exp_neg,two_mul,exp_add]
  have hx := exp_pos x
  field_simp
  ring

/-- Both a local and a tail bound from one exact difference. -/
theorem half_tanh_bounds {s σ : ℝ} (h : σ ≤ s) :
    |1/2*tanh s - 1/2*tanh σ| ≤ 2*(s-σ) / exp (2*σ) ∧
    |1/2*tanh s - 1/2*tanh σ| ≤ 1 / exp (2*σ) := by
  have hs := exp_pos (2*s)
  have ht := exp_pos (2*σ)
  have hle : exp (2*σ) ≤ exp (2*s) := exp_monotone (by linarith)
  have hx : 1/(1+exp (2*s)) ≤ 1/(1+exp (2*σ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [show 1/2*tanh s - 1/2*tanh σ =
    (1/2 - 1/2*tanh σ) - (1/2 - 1/2*tanh s) by ring,
    half_tanh_logistic, half_tanh_logistic, abs_of_nonneg (sub_nonneg.mpr hx)]
  constructor
  · have hc := add_one_le_exp (2*σ-2*s)
    rw [exp_sub,le_div_iff₀ hs] at hc
    calc
      _ = (exp (2*s) - exp (2*σ)) / ((1+exp (2*σ))*(1+exp (2*s))) := by
        field_simp
        ring
      _ ≤ (exp (2*s) - exp (2*σ)) / (exp (2*σ)*exp (2*s)) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hle) (by positivity)
          (mul_le_mul (by linarith) (by linarith) hs.le (by positivity))
      _ ≤ _ := by
        rw [div_le_div_iff₀ (mul_pos ht hs) ht]
        have hd : exp (2*s) - exp (2*σ) ≤ 2*(s-σ)*exp (2*s) := by linarith
        linarith only [mul_le_mul_of_nonneg_right hd ht.le]
  · exact le_trans (sub_le_self _ (by positivity))
      (one_div_le_one_div_of_le ht (by linarith))

end PriceOfLocality
