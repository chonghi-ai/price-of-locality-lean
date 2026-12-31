import PriceOfLocality.LProfile
import PriceOfLocality.LBernstein
import PriceOfLocality.LRootCount

/-! Jensen's formula for the normalized factorization and Lemma 5.1. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Polynomial

theorem rootLog_mean {R : ℝ} {w : ℂ} (hw : w ≠ 0) (hR : 0 < R) :
    circleAverage (rootLog R w) 0 1 = if ‖w‖ < R then log (R/‖w‖) else 0 := by
  unfold rootLog
  rw [circleAverage_fun_add (circleIntegrable_log_norm_sub_const _)
    (circleIntegrable_const _ _ _),circleAverage_const,
    circleAverage_log_norm_sub_const_eq_posLog,posLog_def,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hp := norm_pos_iff.mpr hw
  split
  · rename_i h
    rw [max_eq_left (log_nonpos (by positivity) ((div_le_one hR).mpr h.le)),zero_add]
  · rename_i h
    rw [max_eq_right (log_nonneg ((one_le_div hR).mpr (not_lt.mp h))),
      log_div hp.ne' hR.ne',log_div hR.ne' hp.ne']
    ring

theorem radial_mean {s : Multiset ℂ} (hs : ∀ w ∈ s, w ≠ 0) {R : ℝ} (hR : 0 < R) :
    circleAverage (radial s R) 0 1 = mass s R := by
  induction s using Multiset.induction_on with
  | empty =>
    have he : radial 0 R = fun _ => 0 := by funext z; simp [radial,factors]
    simp [he,circleAverage_const,mass,near]
  | cons w s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    rw [circleAverage_congr_codiscreteWithin (radial_cons hs.1 hs.2 hR) one_ne_zero,
      circleAverage_fun_add (rootLog_integrable R w) (radial_integrable hs.2 hR),
      rootLog_mean hs.1 hR,ih hs.2]
    by_cases hw : ‖w‖ < R <;> simp [mass,near,hw]

theorem jensen_formula {B : ℝ[X]} (h0 : 0 < B.eval 0) {R : ℝ} (hR : 0 < R) :
    circleAverage (profile B R) 0 1 = mass (rootsC B) R - height B := by
  rw [circleAverage_congr_codiscreteWithin (profile_ae h0 hR) one_ne_zero,
    circleAverage_fun_sub (radial_integrable (rootsC_ne h0) hR) (circleIntegrable_const _ _ _),
    circleAverage_const,radial_mean (rootsC_ne h0) hR]

theorem profile_le {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) {R : ℝ} (hR : 0 < R) (z : ℂ) (hz : ‖z‖ = 1) :
    profile B R z ≤ m*R := by
  have hu := bernstein hm hb ((R:ℂ)*z)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,hz,mul_one] at hu
  unfold profile
  rcases (norm_nonneg ((B.map (algebraMap ℝ ℂ)).eval ((R:ℂ)*z))).eq_or_lt with h | h
  · rw [← h,log_zero]; positivity
  · exact (log_le_iff_le_exp h).mpr hu

theorem jensen_mass {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) (h0 : 0 < B.eval 0) {R : ℝ} (hR : 0 < R) :
    mass (rootsC B) R ≤ height B + m*R := by
  have h := circleAverage_mono_on_of_le_circle (profile_integrable h0 hR)
    (a := m*R) (fun z hz => profile_le hm hb hR z (by simpa [Metric.mem_sphere] using hz))
  rw [jensen_formula h0 hR] at h
  linarith

theorem jensen_count {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) (h0 : 0 < B.eval 0) (R : ℝ) (hR : 0 < R) :
    (count (rootsC B) R : ℝ) ≤ height B + exp 1 * m * R := by
  apply (count_le_mass _ (rootsC_ne h0) hR).trans
  convert jensen_mass hm hb h0 (mul_pos (exp_pos 1) hR) using 1
  ring

end PriceOfLocality.Lower
