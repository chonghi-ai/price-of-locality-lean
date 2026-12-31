import PriceOfLocality.ScaleError
import PriceOfLocality.ScalePrimitive
import PriceOfLocality.Kernel

/-! From the cubic primitive estimate to the uniform error in Lemma 6.6. -/
noncomputable section
namespace PriceOfLocality
open Real Set Polynomial

/-- Local bound. A cubic excess is controlled by the logistic decay. -/
theorem scale_near {j β t y : ℝ} (hj : 0 < j) (hb : 0 < β) (ht : 0 ≤ t)
    (hjt : j*t ≤ 1) (hl : t - cubicCoeff*j^2*t^3 ≤ y) (hu : y ≤ t) :
    |1/2 * tanh (β*t) - 1/2 * tanh (β*y)| ≤ j^2/β^2 := by
  have hsq : (j*t)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg hj.le ht) hjt 2
  have hc := mul_le_mul cubicCoeff_bounds.2 hsq (sq_nonneg _) (by norm_num)
  have hy : t/2 ≤ y := by
    linarith only [ht, hl, mul_le_mul_of_nonneg_right hc ht]
  have he : exp (β*t) ≤ exp (2*(β*y)) := by
    apply exp_monotone
    linarith only [mul_le_mul_of_nonneg_left hy hb.le]
  have hs := mul_le_mul_of_nonneg_left hu hb.le
  apply le_trans (half_tanh_bounds hs).1
  rw [div_le_iff₀ (exp_pos _)]
  calc
    _ ≤ 2*β*(cubicCoeff*j^2*t^3) := by
      linarith only [mul_le_mul_of_nonneg_left hl hb.le]
    _ = j^2/β^2 * (2*cubicCoeff*(β*t)^3) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((scale_cubic_exp (mul_nonneg hb.le ht)).trans he) (by positivity)

/-- Beyond the local region it suffices to evaluate the lower bound at 1/j. -/
theorem scale_far {j β t y : ℝ} (hj : 0 < j) (hb : 0 < β)
    (hl : 1/j - cubicCoeff*j^2*(1/j)^3 ≤ y) (hu : y ≤ t) :
    |1/2 * tanh (β*t) - 1/2 * tanh (β*y)| ≤ j^2/β^2 := by
  have he : 1/j - cubicCoeff*j^2*(1/j)^3 = (1-cubicCoeff)/j := by
    field_simp
  rw [he, div_le_iff₀ hj] at hl
  have hy : β/j ≤ 2*(β*y) := by
    rw [div_le_iff₀ hj]
    have h₁ : 1 ≤ 2*(y*j) := by linarith [cubicCoeff_bounds.2]
    linarith only [mul_le_mul_of_nonneg_left h₁ hb.le]
  have hexp := (scale_square_exp (show 0 ≤ β/j by positivity)).trans (exp_monotone hy)
  rw [div_pow,div_le_iff₀ (by positivity : 0 < j^2)] at hexp
  apply le_trans (half_tanh_bounds (mul_le_mul_of_nonneg_left hu hb.le)).2
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [hexp]

theorem scalePrimitive_cubic {J : ℕ} (hJ : Odd J) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t - cubicCoeff*(J:ℝ)^2*t^3 ≤ (scalePrimitive (scaleKernel J)).eval t ∧
    (scalePrimitive (scaleKernel J)).eval t ≤ t := by
  have hb := scalePrimitive_bounds (K := scaleKernel J) (A := π^2/12 * (J:ℝ)^2)
    (fun _ h => scaleKernel_bounds hJ h) ht
  unfold cubicCoeff
  exact ⟨by linarith only [hb.1],hb.2⟩

theorem scalePrimitive_error_nonneg {J : ℕ} (hJ : Odd J) {β t : ℝ}
    (hb : 0 < β) (ht : t ∈ Icc (0:ℝ) 1) :
    |target β t - target β ((scalePrimitive (scaleKernel J)).eval t)| ≤
      (J:ℝ)^2/β^2 := by
  have hj := kernel_index_pos hJ
  obtain ⟨hl,hu⟩ := scalePrimitive_cubic hJ ht
  rcases le_or_gt ((J:ℝ)*t) 1 with h | h
  · exact scale_near hj hb ht.1 h hl hu
  have ht' : 1 / (J:ℝ) ≤ t := (div_le_iff₀ hj).mpr (by linarith)
  have hm := scalePrimitive_strict (scaleKernel_zero hJ) (scaleKernel_nonneg hJ)
  have hI : 1 / (J:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by positivity, ht'.trans ht.2⟩
  exact scale_far hj hb ((scalePrimitive_cubic hJ hI).1.trans (hm.monotone ht')) hu

theorem scalePrimitive_error {J : ℕ} (hJ : Odd J) {β : ℝ}
    (hb : 0 < β) {t : ℝ} (ht : t ∈ band) :
    |target β t - target β ((scalePrimitive (scaleKernel J)).eval t)| ≤
      (J:ℝ)^2/β^2 := by
  rcases le_total 0 t with h | h
  · exact scalePrimitive_error_nonneg hJ hb ⟨h,ht.2⟩
  have hn : -t ∈ Icc (0:ℝ) 1 := ⟨neg_nonneg.mpr h, by linarith [ht.1]⟩
  have he := scalePrimitive_error_nonneg hJ hb hn
  rw [scalePrimitive_odd (scaleKernel_even hJ), target, target, mul_neg, mul_neg,
      Real.tanh_neg, Real.tanh_neg, mul_neg, mul_neg, neg_sub_neg, abs_sub_comm] at he
  exact he

end PriceOfLocality
