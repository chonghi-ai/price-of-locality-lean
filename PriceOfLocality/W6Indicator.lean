import PriceOfLocality.W6Compression
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Indicator tests recover both essential bounds, with no assumption of
continuity. In particular, the multiplier estimate is sharp. -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal
variable {n p : ℝ → ℝ}

def probe {s : Set Momentum} (hs : MeasurableSet s) : WaveSpace :=
  indicatorConstLp 2 hs (measure_ne_top haar s) (1:ℂ)

theorem probe_ae {s : Set Momentum} (hs : MeasurableSet s) :
    ∀ᵐ t ∂haar.restrict s, probe hs t = 1 := by
  have h : ∀ᵐ t ∂haar, t ∈ s → probe hs t = 1 := indicatorConstLp_coeFn_mem
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hs] with t he ht
  exact he ht

theorem probe_inner {s : Set Momentum} (hs : MeasurableSet s) (g : WaveSpace) :
    ⟪probe hs,g⟫_ℂ = ∫ t in s, g t ∂haar := by
  rw [probe,L2.inner_indicatorConstLp_eq_setIntegral_inner]
  simp only [RCLike.inner_apply,map_one,mul_one]

theorem probe_norm {s : Set Momentum} (hs : MeasurableSet s) :
    ‖probe hs‖ ^ 2 = haar.real s := by
  have h : ⟪probe hs,probe hs⟫_ℂ = (haar.real s:ℂ) := by
    rw [probe_inner,integral_congr_ae (show probe hs =ᵐ[haar.restrict s] (fun _ => (1:ℂ))
      from probe_ae hs),setIntegral_const,Complex.real_smul,mul_one]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),h]
  rfl

theorem probe_diff (hn : symbol n) (hp : symbol p) {s : Set Momentum} (hs : MeasurableSet s) :
    (⟪probe hs,(multiplier hn - multiplier hp) (probe hs)⟫_ℂ).re =
      ∫ t in s, momentum n t - momentum p t ∂haar := by
  have h : (∫ t in s, (multiplier hn - multiplier hp) (probe hs) t ∂haar) =
      ∫ t in s, ((momentum n t - momentum p t:ℝ):ℂ) ∂haar := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (diff_ae hn hp (probe hs)),probe_ae hs] with t he ht
    rw [he,ht,mul_one]
  rw [probe_inner,h,integral_complex_ofReal,Complex.ofReal_re]

theorem error_of_forms (hn : symbol n) (hp : symbol p) {c : ℝ}
    (h : ∀ u : WaveSpace, |(⟪u,(multiplier hn - multiplier hp) u⟫_ℂ).re| ≤ c * ‖u‖ ^ 2) :
    chainError n p ≤ c := by
  have hb (s : Set Momentum) (hs : MeasurableSet s) :
      |∫ t in s, momentum n t - momentum p t ∂haar| ≤ c * haar.real s := by
    simpa only [probe_norm,probe_diff] using h (probe hs)
  have hi := (momentum_integrable hn).sub (momentum_integrable hp)
  have hu := ae_le_of_forall_setIntegral_le hi (integrable_const c) (by
    intro s hs _
    rw [setIntegral_const,smul_eq_mul,mul_comm (haar.real s) c]
    exact (abs_le.mp (hb s hs)).2)
  have hl := ae_le_of_forall_setIntegral_le (integrable_const (-c)) hi (by
    intro s hs _
    rw [setIntegral_const,smul_eq_mul,mul_neg,mul_comm (haar.real s) c]
    exact (abs_le.mp (hb s hs)).1)
  apply chainError_le
  filter_upwards [hl,hu] with t h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

theorem operator_error (hn : symbol n) (hp : symbol p) :
    ‖multiplier hn - multiplier hp‖ = chainError n p :=
  le_antisymm (diff_bound hn hp) (error_of_forms hn hp (rayleigh_bound _))

end PriceOfLocality.Chain
