import PriceOfLocality.KernelPoly
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A second-difference proof of the finite trigonometric kernel integral
and the pointwise estimates in Lemma 6.6. -/
noncomputable section
namespace PriceOfLocality
open Real

/-- Continuous representative of the squared sine quotient. -/
def kernelWave : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n+2, x => 2 * kernelWave (n+1) x - kernelWave n x + 2 * cos (2 * ((n+1 : ℝ)*x))

theorem kernelWave_continuous (n : ℕ) : Continuous (kernelWave n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact continuous_const
  | one => exact continuous_const
  | more n hn hn' =>
    change Continuous (fun x => 2 * kernelWave (n+1) x - kernelWave n x +
      2 * cos (2 * ((n+1 : ℝ)*x)))
    exact ((continuous_const.mul hn').sub hn).add
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.mul continuous_id))))

theorem kernelWave_sin_sq (n : ℕ) (x : ℝ) :
    kernelWave n x * sin x ^ 2 = sin (n*x) ^ 2 := by
  induction n using Nat.twoStepInduction with
  | zero | one => simp [kernelWave]
  | more n hn hn' =>
    have h (s : ℝ) : sin (s+x)^2 + sin (s-x)^2 =
        2 * sin s^2 + 2 * cos (2*s) * sin x^2 := by
      rw [sin_add, sin_sub, cos_two_mul']
      linear_combination 2 * sin s^2 * (sin_sq_add_cos_sq x)
    have hh := h ((n+1 : ℝ)*x)
    rw [show (n+1 : ℝ)*x + x = ↑(n+2 : ℕ)*x by push_cast; ring,
        show (n+1 : ℝ)*x - x = (n:ℝ)*x by ring] at hh
    rw [kernelWave]
    push_cast at hn' hh ⊢
    linarith only [hn,hn',hh]

theorem kernelWave_upper (n : ℕ) (x : ℝ) :
    kernelWave n x ≤ (n : ℝ)^2 ∧
    kernelWave (n+1) x - kernelWave n x ≤ 2*(n : ℝ)+1 := by
  induction n with
  | zero => simp [kernelWave]
  | succ n ih =>
    have h := cos_le_one (2 * ((n+1 : ℝ)*x))
    constructor
    · push_cast
      linarith only [ih.1,ih.2]
    · rw [kernelWave]
      push_cast
      linarith only [ih.2,h]

theorem kernelWave_lower (n : ℕ) (x : ℝ) :
    (n : ℝ)^2 - (n : ℝ)^2*((n : ℝ)^2-1)/3 * sin x^2 ≤ kernelWave n x ∧
    2*(n : ℝ)+1 - 2/3*(n:ℝ)*(n+1)*(2*n+1)*sin x^2 ≤
      kernelWave (n+1) x - kernelWave n x := by
  induction n with
  | zero => simp [kernelWave]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (kernelWave_upper (n+1) x).1 (sq_nonneg (sin x))
    rw [kernelWave_sin_sq] at h
    push_cast at h
    constructor
    · push_cast
      linarith only [ih.1,ih.2]
    · rw [kernelWave, cos_two_mul']
      push_cast
      linarith only [ih.2,h,sin_sq_add_cos_sq ((n+1 : ℝ)*x)]

theorem kernelWave_integral (n : ℕ) :
    (∫ x in (0:ℝ)..π/2, kernelWave n x) = n*(π/2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [kernelWave]
  | one => simp [kernelWave]
  | more n hn hn' =>
    have hc : (∫ x in (0:ℝ)..π/2, cos (2 * ((n+1 : ℝ)*x))) = 0 := by
      simp_rw [← mul_assoc]
      rw [intervalIntegral.integral_comp_mul_left cos (by positivity), integral_cos,
        show 2 * (n+1 : ℝ) * (π/2) = ↑(n+1 : ℕ)*π by push_cast; ring,
        sin_nat_mul_pi, mul_zero, sin_zero, sub_zero, smul_zero]
    have hf : Continuous (fun x => 2 * kernelWave (n+1) x) :=
      continuous_const.mul (kernelWave_continuous _)
    have hg : Continuous (fun x => 2 * cos (2 * ((n+1 : ℝ)*x))) :=
      continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_const.mul continuous_id)))
    have hi := kernelWave_continuous n
    simp only [kernelWave]
    rw [intervalIntegral.integral_add ((hf.sub hi).intervalIntegrable _ _)
      (hg.intervalIntegrable _ _),
      intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hi.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hc, hn, hn']
    push_cast
    ring

end PriceOfLocality
