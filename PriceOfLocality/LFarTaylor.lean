import PriceOfLocality.LBase
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Single-factor remainder for (5.6). A fourth-degree Taylor polynomial
cancels the even powers exactly. The fifth-order error bound is applied
twice, to w and -w. -/
noncomputable section
namespace PriceOfLocality.Lower

theorem far_taylor_four {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    ‖Complex.log (1 + w) - Complex.logTaylor 5 w‖ ≤ ‖w‖^3/10 := by
  have ht := Complex.norm_log_sub_logTaylor_le 4 (show ‖w‖ < 1 by linarith)
  norm_num at ht
  apply ht.trans
  have hu : ‖w‖^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hs : 0 < 1 - ‖w‖ := by linarith
  have hk : 2*‖w‖^2 ≤ 1 - ‖w‖ := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ ‖w‖^3)]

theorem far_taylor_cancel (w : ℂ) :
    Complex.logTaylor 5 (-w) - Complex.logTaylor 5 w + 2*w = -2*w^3/3 := by
  norm_num [Complex.logTaylor, Finset.sum_range_succ]
  ring

theorem far_log_cubic_complex {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    ‖Complex.log (1-w) - Complex.log (1+w) + 2*w‖ ≤ (8/9)*‖w‖^3 := by
  have h₁ := far_taylor_four (w := -w) (by rwa [norm_neg])
  rw [norm_neg, ← sub_eq_add_neg] at h₁
  have h₂ := far_taylor_four hw
  have he : Complex.log (1-w) - Complex.log (1+w) + 2*w =
      (Complex.log (1-w) - Complex.logTaylor 5 (-w) -
        (Complex.log (1+w) - Complex.logTaylor 5 w)) + (-2*w^3/3) := by
    rw [← far_taylor_cancel]
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  have h₃ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  rw [norm_div, norm_mul, norm_neg, Complex.norm_two, norm_pow, Complex.norm_ofNat]
  linarith only [h₃, show 0 ≤ ‖w‖^3 by positivity]

theorem far_log_cubic {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    |Real.log ‖1-w‖ - Real.log ‖1+w‖ + 2*w.re| ≤ (8/9)*‖w‖^3 := by
  have h := (Complex.abs_re_le_norm _).trans (far_log_cubic_complex hw)
  simpa only [Complex.add_re, Complex.sub_re, Complex.log_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] using h

theorem far_pair_nonzero {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    1-w ≠ 0 ∧ 1+w ≠ 0 := by
  constructor
  · intro h
    rw [← sub_eq_zero.mp h, norm_one] at hw
    norm_num at hw
  · intro h
    rw [show w = -1 by linear_combination h, norm_neg, norm_one] at hw
    norm_num at hw

end PriceOfLocality.Lower
