import PriceOfLocality.W6Symbol

/-! Multiplication by the momentum symbol on the Hilbert space L².
Everything is defined up to null sets. -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter AddCircle
open scoped InnerProductSpace
variable {n p : ℝ → ℝ}

theorem mult_mem (hn : symbol n) (f : WaveSpace) :
    MemLp (fun t => (momentum n t:ℂ)*f t) 2 haar := by
  apply MemLp.of_le_mul (c := 1) (Lp.memLp f) ((momentum_meas hn).mul (Lp.aestronglyMeasurable f))
  refine Eventually.of_forall fun t => ?_
  change ‖(momentum n t:ℂ) * f t‖ ≤ 1 * ‖f t‖
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (momentum_mem hn t).1]
  exact mul_le_mul_of_nonneg_right (momentum_mem hn t).2 (norm_nonneg _)

def mult (hn : symbol n) (f : WaveSpace) : WaveSpace := (mult_mem hn f).toLp _

theorem mult_coe (hn : symbol n) (f : WaveSpace) :
    ∀ᵐ t ∂haar, mult hn f t = (momentum n t:ℂ)*f t := (mult_mem hn f).coeFn_toLp

def multLin (hn : symbol n) : WaveSpace →ₗ[ℂ] WaveSpace where
  toFun := mult hn
  map_add' f g := by
    apply Lp.ext
    filter_upwards [mult_coe hn (f+g),Lp.coeFn_add (mult hn f) (mult hn g),
      mult_coe hn f,mult_coe hn g,Lp.coeFn_add f g] with t ht he hf hg ha
    simp only [Pi.add_apply] at ht he hf hg ha
    rw [ht,he,hf,hg,ha,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mult_coe hn (c • f),Lp.coeFn_smul c (mult hn f),mult_coe hn f,
      Lp.coeFn_smul c f] with t ht he hf hc
    simp only [Pi.smul_apply,smul_eq_mul] at ht he hf hc
    rw [ht,hc,RingHom.id_apply,he,hf,mul_left_comm]

theorem mult_bound (hn : symbol n) (f : WaveSpace) : ‖mult hn f‖ ≤ 1*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mult_coe hn f] with t ht
  rw [ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (momentum_mem hn t).1]
  exact mul_le_mul_of_nonneg_right (momentum_mem hn t).2 (norm_nonneg _)

def multiplier (hn : symbol n) : WaveSpace →L[ℂ] WaveSpace :=
  (multLin hn).mkContinuous 1 (mult_bound hn)

theorem multiplier_ae (hn : symbol n) (f : WaveSpace) :
    ∀ᵐ t ∂haar, multiplier hn f t = (momentum n t:ℂ)*f t := mult_coe hn f

theorem diff_ae (hn : symbol n) (hp : symbol p) (f : WaveSpace) :
    ∀ᵐ t ∂haar, (multiplier hn - multiplier hp) f t =
      ((momentum n t-momentum p t:ℝ):ℂ)*f t := by
  filter_upwards [Lp.coeFn_sub (multiplier hn f) (multiplier hp f),
    multiplier_ae hn f, multiplier_ae hp f] with t he hf hg
  rw [ContinuousLinearMap.sub_apply,he,Pi.sub_apply,hf,hg,Complex.ofReal_sub,sub_mul]

theorem diff_bound (hn : symbol n) (hp : symbol p) :
    ‖multiplier hn - multiplier hp‖ ≤ chainError n p := by
  apply ContinuousLinearMap.opNorm_le_bound _ (chainError_nonneg hn hp)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [diff_ae hn hp f,chainError_bound hn hp] with t he ht
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

end PriceOfLocality.Chain
