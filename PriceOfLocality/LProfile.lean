import PriceOfLocality.LRootBase
import PriceOfLocality.LCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-! Normalization to the unit circle and additivity outside a finite exceptional set. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Polynomial Metric Filter

def radial (s : Multiset ℂ) (R : ℝ) (z : ℂ) : ℝ := log ‖factors s (R*z)‖
def profile (B : ℝ[X]) (R : ℝ) (z : ℂ) : ℝ :=
  log ‖(B.map (algebraMap ℝ ℂ)).eval ((R:ℂ)*z)‖
def rootLog (R : ℝ) (w z : ℂ) : ℝ := log ‖z-w/(R:ℂ)‖ + log (R/‖w‖)

theorem rootLog_integrable (R : ℝ) (w : ℂ) : CircleIntegrable (rootLog R w) 0 1 :=
  (circleIntegrable_log_norm_sub_const _).add (circleIntegrable_const _ _ _)

theorem radial_avoid (s : Multiset ℂ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ z in codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|), (R:ℂ)*z ∉ s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    filter_upwards [ih,unit_except (w/R)] with z hz he
    rw [Multiset.mem_cons]
    exact not_or.mpr ⟨fun h => he ((eq_div_iff (Complex.ofReal_ne_zero.mpr hR.ne')).mpr
      ((mul_comm _ _).trans h)), hz⟩

theorem radial_cons {w : ℂ} {s : Multiset ℂ} {R : ℝ}
    (hw : w ≠ 0) (hs : ∀ v ∈ s, v ≠ 0) (hR : 0 < R) :
    radial (w ::ₘ s) R =ᶠ[codiscreteWithin (sphere 0 |(1:ℝ)|)]
      fun z => rootLog R w z + radial s R z := by
  filter_upwards [radial_avoid s hR,unit_except (w/R)] with z hz hne
  have hrc := Complex.ofReal_ne_zero.mpr hR.ne'
  have he : 1 - (R:ℂ)*z/w = (z-w/(R:ℂ)) * (-(R:ℂ)/w) := by field_simp; ring
  have hn := sub_ne_zero.mpr hne
  have he' : factors (w ::ₘ s) ((R:ℂ)*z) =
      ((z-w/(R:ℂ)) * (-(R:ℂ)/w)) * factors s ((R:ℂ)*z) := by
    rw [← he]
    simp [factors]
  have hp := div_ne_zero (neg_ne_zero.mpr hrc) hw
  dsimp [radial,rootLog]
  rw [he', norm_mul,log_mul (norm_ne_zero_iff.mpr (mul_ne_zero hn hp))
    (norm_ne_zero_iff.mpr (factors_ne_zero hs hz)), norm_mul,
    log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hp), norm_div,
    norm_neg, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]

theorem radial_integrable {s : Multiset ℂ} (hs : ∀ v ∈ s, v ≠ 0) {R : ℝ} (hR : 0 < R) :
    CircleIntegrable (radial s R) 0 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    have he : radial 0 R = fun _ => 0 := by funext z; simp [radial,factors]
    rw [he]; exact circleIntegrable_const _ _ _
  | cons w s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    exact CircleIntegrable.congr_codiscreteWithin (radial_cons hs.1 hs.2 hR).symm
      ((rootLog_integrable R w).add (ih hs.2))

theorem profile_ae {B : ℝ[X]} (h0 : 0 < B.eval 0) {R : ℝ} (hR : 0 < R) :
    profile B R =ᶠ[codiscreteWithin (sphere 0 |(1:ℝ)|)]
      fun z => radial (rootsC B) R z - height B := by
  filter_upwards [radial_avoid (rootsC B) hR] with z hz
  have hn := factors_ne_zero (rootsC_ne h0) hz
  dsimp [profile,radial,height]
  rw [rootsC_eval h0,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0,
    log_mul h0.ne' (norm_ne_zero_iff.mpr hn),one_div,log_inv]
  ring

theorem profile_integrable {B : ℝ[X]} (h0 : 0 < B.eval 0) {R : ℝ} (hR : 0 < R) :
    CircleIntegrable (profile B R) 0 1 := by
  refine CircleIntegrable.congr_codiscreteWithin (profile_ae h0 hR).symm ?_
  simp only [sub_eq_add_neg]
  exact (radial_integrable (rootsC_ne h0) hR).add (circleIntegrable_const _ _ _)

end PriceOfLocality.Lower
