import PriceOfLocality.KernelWave

/-! Pointwise and integral bounds for the polynomial kernel of Lemma 6.6. -/
noncomputable section
namespace PriceOfLocality
open Real Polynomial

variable {J : ℕ}

theorem scaleKernel_sin (hJ : Odd J) (x : ℝ) :
    (scaleKernel J).eval (sin x) = kernelWave J x / (J:ℝ)^2 := by
  have hp := kernel_index_pos hJ
  by_cases hx : sin x = 0
  · have hl := (kernelWave_lower J x).1
    rw [hx] at hl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hl
    rw [hx, scaleKernel_zero hJ, le_antisymm (kernelWave_upper J x).1 hl,
      div_self (by positivity)]
  · rw [scaleKernel_eval hJ hx, div_pow, kernel_chebyshev_sin_sq hJ,
      ← kernelWave_sin_sq, mul_pow]
    field_simp

theorem scaleKernel_bounds (hJ : Odd J) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    1 - π^2/12 * (J:ℝ)^2 * u^2 ≤ (scaleKernel J).eval u ∧
    (scaleKernel J).eval u ≤ 1 := by
  obtain ⟨x,rfl⟩ := (show u ∈ Set.range sin from
    Real.range_sin.symm ▸ (show u ∈ Set.Icc (-1:ℝ) 1 from
      ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hu.1, hu.2⟩))
  rw [scaleKernel_sin hJ]
  have hp := kernel_index_pos hJ
  have hs : 0 < (J:ℝ)^2 := by positivity
  refine ⟨(le_div_iff₀ hs).mpr ?_, (div_le_one hs).mpr (kernelWave_upper J x).1⟩
  have hπ : 4 ≤ π^2 := by nlinarith [Real.two_le_pi]
  apply le_trans _ (kernelWave_lower J x).1
  have ht := mul_nonneg (sub_nonneg.mpr hπ) (mul_nonneg (show 0 ≤ (J:ℝ)^4 by positivity)
    (sq_nonneg (sin x)))
  linarith only [ht, mul_nonneg hs.le (sq_nonneg (sin x))]

/-- Integrate the exact identity by changing variables to sine. -/
theorem scaleKernel_angle_integral (hJ : Odd J) :
    (∫ x in (0:ℝ)..π/2, (scaleKernel J).eval (sin x)) = π / (2 * (J:ℝ)) := by
  simp_rw [scaleKernel_sin hJ]
  rw [intervalIntegral.integral_div, kernelWave_integral]
  have hp := kernel_index_pos hJ
  field_simp

theorem scaleKernel_integral (hJ : Odd J) :
    (∫ t in (0:ℝ)..1, (scaleKernel J).eval t) ≤ π / (2 * (J:ℝ)) := by
  have hc : Continuous (fun t => (scaleKernel J).eval t) := (scaleKernel J).continuous
  have hs := hc.comp Real.continuous_sin
  have he := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π/2)
    (fun x _ => Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn hc
  rw [Real.sin_zero, Real.sin_pi_div_two] at he
  rw [← he, ← scaleKernel_angle_integral hJ]
  exact intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
    ((hs.mul Real.continuous_cos).intervalIntegrable _ _) (hs.intervalIntegrable _ _)
    (fun x _ => mul_le_of_le_one_right (scaleKernel_nonneg hJ _) (Real.cos_le_one x))

end PriceOfLocality
