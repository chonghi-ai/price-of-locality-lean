import PriceOfLocality.LMomentEdge
import PriceOfLocality.LJensen

/-! Summation of the first Fourier coefficient with boundary roots in the far set. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Polynomial ComplexConjugate

theorem rootLog_moment {w : ℂ} {R : ℝ} (hR : 0 < R) :
    moment (rootLog R w) =
      if ‖w‖ < R then -(conj w / R)/2 else -((R:ℂ) * w⁻¹)/2 := by
  unfold rootLog
  rw [moment_add (circleIntegrable_log_norm_sub_const _) (circleIntegrable_const _ _ _),
      moment_const,add_zero]
  have hh : ‖w/(R:ℂ)‖ = ‖w‖/R := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  split
  · rename_i h
    rw [moment_log_near (by rw [hh]; exact (div_lt_one hR).mpr h),map_div₀,Complex.conj_ofReal]
  · rename_i h
    rw [moment_log_far (by rw [hh]; exact (one_le_div hR).mpr (not_lt.mp h)),
      inv_div,div_eq_mul_inv (R:ℂ) w]

theorem radial_moment {s : Multiset ℂ} (hs : ∀ w ∈ s, w ≠ 0) {R : ℝ} (hR : 0 < R) :
    moment (radial s R) =
      -(((near s R).map (fun w => conj w)).sum / R +
       (R:ℂ) * ((far s R).map (fun w => w⁻¹)).sum) / 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    have he : radial 0 R = fun _ => 0 := by funext z; simp [radial,factors]
    simp [he,moment_const,near,far]
  | cons w s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    rw [moment_eq (radial_cons hs.1 hs.2 hR),
        moment_add (rootLog_integrable R w) (radial_integrable hs.2 hR),
        rootLog_moment hR, ih hs.2]
    rcases lt_or_ge ‖w‖ R with h|h
    · simp [near,far,h,not_le.mpr h]; ring
    · simp [near,far,h,not_lt.mpr h]; ring

theorem first_moment {B : ℝ[X]} (h0 : 0 < B.eval 0) {R : ℝ} (hR : 0 < R) :
    ((far (rootsC B) R).map (fun w => w⁻¹)).sum =
      (-2:ℂ) / R * moment (profile B R) -
      ((near (rootsC B) R).map (fun w => conj w)).sum / (R:ℂ)^2 := by
  have hrc := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [moment_eq (profile_ae h0 hR),moment_sub (radial_integrable (rootsC_ne h0) hR)
    (circleIntegrable_const _ _ _),moment_const,sub_zero,radial_moment (rootsC_ne h0) hR]
  field_simp
  ring

/-- Equation (5.4) with the original angular integral. -/
theorem first_moment_integral {B : ℝ[X]} (h0 : 0 < B.eval 0) {R : ℝ} (hR : 0 < R) :
    ((far (rootsC B) R).map (fun w => w⁻¹)).sum =
      (-1 : ℂ) / ((π:ℂ) * R) * (∫ θ in (0:ℝ)..2*π,
        (log ‖(B.map (algebraMap ℝ ℂ)).eval (R*Complex.exp (θ*Complex.I))‖ : ℂ) *
          Complex.exp (-(θ*Complex.I))) -
      ((near (rootsC B) R).map (fun w => conj w)).sum / (R:ℂ)^2 := by
  rw [first_moment h0 hR, moment, circleAverage,Complex.real_smul]
  congr 1
  have hc (θ : ℝ) : profile B R (circleMap 0 1 θ) • conj (circleMap 0 1 θ) =
      (log ‖(B.map (algebraMap ℝ ℂ)).eval (R*Complex.exp (θ*Complex.I))‖ : ℂ) *
        Complex.exp (-(θ*Complex.I)) := by
    simp [circleMap,Complex.real_smul,profile,← Complex.exp_conj]
  simp_rw [hc]
  push_cast
  ring

end PriceOfLocality.Lower
