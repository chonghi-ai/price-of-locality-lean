import PriceOfLocality.Kernel
import PriceOfLocality.ScalePrimitive

/-! The odd polynomial change of scale and its exact slope, Lemma 6.6. -/
noncomputable section
namespace PriceOfLocality
open Polynomial Real Set

def scaleSlope (J : ℕ) : ℝ := ((scalePrimitive (scaleKernel J)).eval 1)⁻¹

def scaleMap (J : ℕ) : Polynomial ℝ := C (scaleSlope J) * scalePrimitive (scaleKernel J)

variable {J : ℕ}

theorem scalePrimitive_one_pos (hJ : Odd J) : 0 < (scalePrimitive (scaleKernel J)).eval 1 := by
  have h := scalePrimitive_strict (scaleKernel_zero hJ) (scaleKernel_nonneg hJ) zero_lt_one
  simpa only [(scalePrimitive_spec (scaleKernel J)).2] using h

theorem scaleSlope_pos (hJ : Odd J) : 0 < scaleSlope J :=
  inv_pos.mpr (scalePrimitive_one_pos hJ)

theorem scaleSlope_lower (hJ : Odd J) : 2*(J:ℝ)/π ≤ scaleSlope J := by
  have hi := scaleKernel_integral hJ
  rw [← scalePrimitive_eval] at hi
  simpa only [inv_div] using inv_anti₀ (scalePrimitive_one_pos hJ) hi

theorem scaleMap_degree (hJ : Odd J) : (scaleMap J).natDegree = 2*J-1 := by
  rw [scaleMap, natDegree_C_mul (scaleSlope_pos hJ).ne',
    scalePrimitive_degree (scaleKernel_zero hJ), scaleKernel_degree hJ]
  obtain ⟨k,rfl⟩ := hJ
  omega

theorem scaleMap_odd (hJ : Odd J) (t : ℝ) :
    (scaleMap J).eval (-t) = -(scaleMap J).eval t := by
  rw [scaleMap, eval_mul, eval_mul, eval_C, eval_C,
    scalePrimitive_odd (scaleKernel_even hJ), mul_neg]

theorem scaleMap_strict (hJ : Odd J) : StrictMono (fun t => (scaleMap J).eval t) := by
  intro a b hab
  simp only [scaleMap, eval_mul, eval_C]
  exact mul_lt_mul_of_pos_left
    (scalePrimitive_strict (scaleKernel_zero hJ) (scaleKernel_nonneg hJ) hab)
    (scaleSlope_pos hJ)

theorem scaleMap_one (hJ : Odd J) : (scaleMap J).eval 1 = 1 := by
  rw [scaleMap, eval_mul, eval_C, scaleSlope, inv_mul_cancel₀ (scalePrimitive_one_pos hJ).ne']

theorem scaleMap_image (hJ : Odd J) : (fun t => (scaleMap J).eval t) '' band = band := by
  have hm := (scaleMap_strict hJ).monotone
  have hp := scaleMap_one hJ
  have hn := (scaleMap_odd hJ 1).trans (congrArg Neg.neg hp)
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨hn.ge.trans (hm hx.1), (hm hx.2).trans hp.le⟩
  · have h := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (scaleMap J).continuousOn
    rw [hn,hp] at h
    exact h

theorem scaleMap_slope (hJ : Odd J) :
    HasDerivAt (fun t => (scaleMap J).eval t) (scaleSlope J) 0 := by
  have h := ((scalePrimitive (scaleKernel J)).hasDerivAt 0).const_mul (scaleSlope J)
  simpa only [scaleMap, eval_mul, eval_C, (scalePrimitive_spec (scaleKernel J)).1,
    scaleKernel_zero hJ, mul_one] using h

end PriceOfLocality
