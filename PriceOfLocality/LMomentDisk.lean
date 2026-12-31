import PriceOfLocality.LCircle
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The first Fourier moment of a real part, using removable division at the origin. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real ComplexConjugate Metric Set

theorem moment_analytic {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (h0 : f 0 = 0) : moment (fun z => (f z).re) = deriv f 0 / 2 := by
  have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds 0 zero_lt_one)).mpr hf
  have he : DifferentiableOn ℂ (fun z => z * f z) (closedBall 0 1) :=
    differentiableOn_id.mul hf
  have hid := ContinuousOn.circleIntegrable zero_le_one
    (hd.continuousOn.mono sphere_subset_closedBall)
  have hie := ContinuousOn.circleIntegrable zero_le_one
    (he.continuousOn.mono sphere_subset_closedBall)
  have hic : CircleIntegrable (fun z => conj (z * f z)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one
      ((Complex.continuous_conj.comp_continuousOn he.continuousOn).mono sphere_subset_closedBall)
  have eq : (2:ℂ) • moment (fun z => (f z).re) =
      circleAverage (fun z => dslope f 0 z + conj (z * f z)) 0 1 := by
    rw [moment, ← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖ = 1 := by simpa [mem_sphere] using hz
    have hne := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    simp only [dslope_of_ne _ hne,slope_def_field,h0,sub_zero,div_eq_mul_inv,
      Complex.inv_eq_conj hn,map_mul,smul_eq_mul,Complex.real_smul]
    have ha := Complex.add_conj (f z)
    push_cast at ha
    linear_combination -conj z * ha
  rw [circleAverage_fun_add hid hic, unit_mean hd, dslope_same,
    conj_avg hie, unit_mean he, zero_mul, map_zero, add_zero, smul_eq_mul] at eq
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0), mul_comm]
  exact eq

theorem moment_log_inside {a : ℂ} (ha : ‖a‖ < 1) :
    moment (fun z => log ‖1-a*z‖) = -a/2 := by
  let f (z : ℂ) := Complex.log (1-a*z)
  have hs : ∀ z ∈ closedBall (0:ℂ) 1, 1-a*z ∈ Complex.slitPlane := by
    intro z hz
    rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    have hn : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
    rw [norm_neg,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hn) ha
  have hd : DifferentiableOn ℂ f (closedBall 0 1) :=
    (show DifferentiableOn ℂ (fun z => 1-a*z) (closedBall 0 1) by fun_prop).clog hs
  have he : HasDerivAt f (-a) 0 := by
    simpa [f] using (((hasDerivAt_id' (0:ℂ)).const_mul a).const_sub 1).clog
      (hs 0 (mem_closedBall_self zero_le_one))
  simpa only [he.deriv, f, Complex.log_re] using moment_analytic hd (by simp [f])

theorem moment_log_near {a : ℂ} (ha : ‖a‖ < 1) :
    moment (fun z => log ‖z-a‖) = -(conj a)/2 := by
  rw [← moment_log_inside (a := conj a) (by simpa using ha)]
  apply moment_sphere
  intro z hz
  have he : ‖1-conj a*z‖ = ‖z-a‖ := by
    have hh : (conj z - conj a)*z = 1-conj a*z := by
      rw [sub_mul, mul_comm (conj z), Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
      simp
    rw [← hh, norm_mul,hz,mul_one,← map_sub, Complex.norm_conj]
  rw [he]

end PriceOfLocality.Lower
