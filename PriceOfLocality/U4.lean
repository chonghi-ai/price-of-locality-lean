import PriceOfLocality.ScaleMap
import PriceOfLocality.ScaleEstimate
import PriceOfLocality.Trade

/-! Lemma 6.6 and Corollary 6.7. The polynomial is fixed before choosing β. -/
noncomputable section
namespace PriceOfLocality
open Real Polynomial Set

variable {m J : ℕ} {β δ : ℝ}

theorem scaleMap_cubic (hJ : Odd J) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    scaleSlope J * (t - π^2/36 * (J:ℝ)^2*t^3) ≤ (scaleMap J).eval t ∧
    (scaleMap J).eval t ≤ scaleSlope J * t := by
  obtain ⟨hl,hu⟩ := scalePrimitive_cubic hJ ht
  rw [scaleMap,eval_mul,eval_C]
  exact ⟨mul_le_mul_of_nonneg_left hl (scaleSlope_pos hJ).le,
    mul_le_mul_of_nonneg_left hu (scaleSlope_pos hJ).le⟩

theorem scaleMap_error (hJ : Odd J) (hb : 0 < β) (t : ℝ) (ht : t ∈ band) :
    |target β t - target (β / scaleSlope J) ((scaleMap J).eval t)| ≤
      (J:ℝ)^2/β^2 := by
  have hp := scaleSlope_pos hJ
  have he : target (β / scaleSlope J) ((scaleMap J).eval t) =
      target β ((scalePrimitive (scaleKernel J)).eval t) := by
    rw [target,target,scaleMap,eval_mul,eval_C,← mul_assoc,div_mul_cancel₀ _ hp.ne']
  rw [he]
  exact scalePrimitive_error hJ hb ht

/-- (6.17) in the pointwise form of a uniform error estimate. -/
theorem change_of_scale (hJ : Odd J) :
    ∃ (p : Polynomial ℝ) (v : ℝ), p.natDegree = 2*J-1 ∧
      (∀ t : ℝ, p.eval (-t) = -p.eval t) ∧ StrictMono (fun t => p.eval t) ∧
      (fun t => p.eval t) '' band = band ∧ HasDerivAt (fun t => p.eval t) v 0 ∧
      2*(J:ℝ)/π ≤ v ∧
      ∀ β : ℝ, 0 < β → ∀ t ∈ band,
        1/2 * |tanh (β*t) - tanh (β/v * p.eval t)| ≤ (J:ℝ)^2/β^2 := by
  refine ⟨scaleMap J,scaleSlope J,scaleMap_degree hJ,scaleMap_odd hJ,scaleMap_strict hJ,
    scaleMap_image hJ,scaleMap_slope hJ,scaleSlope_lower hJ,?_⟩
  intro β hb t ht
  have he := scaleMap_error hJ hb t ht
  rw [target,target,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at he
  exact he

/-- The concrete pair supplied by (6.19), with the original gap as a lower bound. -/
theorem trade_scale (hJ : Odd J) (hb : 0 < β) {q o : Polynomial ℝ}
    (hf : PolFeasible m δ (π*β/(2*(J:ℝ))) q o) :
    let s := tradeSubst J β (scaleSlope J) (scaleMap J)
    PolFeasible ((2*J-1)*m) (δ+(J:ℝ)^2/β^2) β (q.comp s) (o.comp s) ∧
      gap q ≤ gap (q.comp s) := by
  apply trade_pair_explicit hJ hb (scaleMap_degree hJ) (scaleMap_odd hJ) _
    (scaleSlope_lower hJ) (scaleMap_error hJ hb) hf
  intro t ht
  exact (show (fun t => (scaleMap J).eval t) '' band ⊆ band from
    (scaleMap_image hJ).subset) (mem_image_of_mem _ ht)

theorem trade_polValue (hJ : Odd J) (hb : 0 < β) (m : ℕ) (δ : ℝ) :
    polValue m δ (π*β/(2*(J:ℝ))) ≤ polValue ((2*J-1)*m) (δ+(J:ℝ)^2/β^2) β := by
  apply polValue_le_of_transfer
  intro q o hf
  exact ⟨_,_,trade_scale hJ hb hf⟩

theorem trade_circValue (hJ : Odd J) (hb : 0 < β) (m : ℕ) (δ : ℝ) :
    circValue m δ (π*β/(2*(J:ℝ))) ≤ circValue ((2*J-1)*m) (δ+(J:ℝ)^2/β^2) β := by
  rw [circValue_eq_polValue, circValue_eq_polValue]
  exact trade_polValue hJ hb m δ

/-- The first odd index has the removable value everywhere and gives the identity. -/
theorem scaleMap_first : scaleMap 1 = X ∧ scaleSlope 1 = 1 := by
  have hk : scaleKernel 1 = 1 := by
    have hd : (scaleKernel 1).natDegree = 0 := scaleKernel_degree odd_one
    exact (eq_C_of_natDegree_eq_zero hd).trans (by
      rw [coeff_zero_eq_eval_zero, scaleKernel_zero odd_one, map_one])
  have hf (t : ℝ) : (scalePrimitive (scaleKernel 1)).eval t = t := by
    rw [scalePrimitive_eval,hk]
    simp [intervalIntegral.integral_const]
  have hv : scaleSlope 1 = 1 := by rw [scaleSlope,hf,inv_one]
  refine ⟨?_,hv⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Ioo_infinite (by norm_num : (0:ℝ) < 1)).mono
  intro t _
  change (scaleMap 1).eval t = (X : Polynomial ℝ).eval t
  rw [scaleMap,eval_mul,eval_C,hv,one_mul,hf,eval_X]

end PriceOfLocality
