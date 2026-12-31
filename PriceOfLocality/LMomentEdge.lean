import PriceOfLocality.LMomentDisk
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage

/-! At a boundary zero compare the two logarithms in L¹ by a
one-sided estimate and their equal means. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real ComplexConjugate Metric Filter Set

theorem moment_upper_except {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    {a : ℝ} (w : ℂ) (h : ∀ z : ℂ, ‖z‖ = 1 → z ≠ w → f z ≤ a) :
    ‖moment f‖ ≤ a - circleAverage f 0 1 := by
  let g := fun z => if z = w then a else f z
  have he : f =ᶠ[codiscreteWithin (sphere 0 |(1:ℝ)|)] g := by
    filter_upwards [unit_except w] with z hz
    simp [g,hz]
  rw [moment_eq he, circleAverage_congr_codiscreteWithin he one_ne_zero]
  apply moment_upper (CircleIntegrable.congr_codiscreteWithin he hf)
  intro z hz
  dsimp [g]
  split
  · exact le_rfl
  · exact h z hz ‹_›

theorem chord_bound {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    r * ‖z-a‖ ≤ ‖z-r*a‖ := by
  have he : ‖z-r*a‖^2 = (1-r)^2 + r * ‖z-a‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.sq_norm,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
      hz, ha, norm_mul,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      map_mul,Complex.conj_ofReal,← mul_assoc, mul_comm z (r:ℂ), mul_assoc,
      Complex.re_ofReal_mul]
    ring
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,he]
  exact (mul_le_mul_of_nonneg_right (show r^2 ≤ r by nlinarith) (sq_nonneg _)).trans
    (le_add_of_nonneg_left (sq_nonneg _))

theorem moment_log_edge {a : ℂ} (ha : ‖a‖ = 1) :
    moment (fun z => log ‖z-a‖) = -(conj a)/2 := by
  let f := fun z => log ‖z-a‖
  let d : ℝ := ‖moment f - -(conj a)/2‖ / 2
  by_contra bad
  have hd : 0 < d := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr bad))
  let r := exp (-d)
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hn : ‖(r:ℂ)*a‖ < 1 := by simpa [norm_mul, ha,abs_of_pos hr] using hr1
  let g := fun z : ℂ => log ‖z-(r:ℂ)*a‖
  have hi : CircleIntegrable f 0 1 := circleIntegrable_log_norm_sub_const _
  have hj : CircleIntegrable g 0 1 := circleIntegrable_log_norm_sub_const _
  have hs : CircleIntegrable (fun z => f z - g z) 0 1 := by
    simpa only [sub_eq_add_neg] using hi.add hj.neg
  have hbound : ∀ z : ℂ, ‖z‖ = 1 → z ≠ a → f z - g z ≤ d := by
    intro z hz he
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hh := log_le_log (mul_pos hr hp) (chord_bound ha hz hr hr1)
    rw [log_mul hr.ne' hp.ne',show log r = -d from log_exp _] at hh
    dsimp [f,g]
    linarith
  have hb := moment_upper_except hs a hbound
  have hf : circleAverage f 0 1 = 0 := circleAverage_log_norm_sub_const₁ ha
  have hg : circleAverage g 0 1 = 0 := circleAverage_log_norm_sub_const₀ hn
  have hg' : moment g = -(conj ((r:ℂ)*a))/2 := moment_log_near hn
  rw [moment_sub hi hj,circleAverage_fun_sub hi hj,hf,hg,hg',sub_zero,sub_zero] at hb
  have hx : ‖-(conj ((r:ℂ)*a))/2 - -(conj a)/2‖ ≤ d/2 := by
    rw [map_mul,Complex.conj_ofReal, show -((r:ℂ)*conj a)/2 - -(conj a)/2 =
      (↑(1-r):ℂ)*conj a/2 by push_cast; ring, norm_div,norm_mul,Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1),Complex.norm_conj,ha,mul_one]
    have ht : -d + 1 ≤ r := add_one_le_exp _
    linarith
  have hc := (norm_sub_le_norm_sub_add_norm_sub (moment f) (-(conj ((r:ℂ)*a))/2)
    (-(conj a)/2)).trans (add_le_add hb hx)
  have hde : ‖moment f - -(conj a)/2‖ = 2*d := by unfold d; ring
  linarith

theorem moment_log_far {a : ℂ} (ha : 1 ≤ ‖a‖) :
    moment (fun z => log ‖z-a‖) = -a⁻¹/2 := by
  rcases ha.eq_or_lt with h | h
  · rw [moment_log_edge h.symm,Complex.inv_eq_conj h.symm]
  have hp := norm_pos_iff.mp (zero_lt_one.trans h)
  have hi : ‖a⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have hm : CircleIntegrable (fun z => log ‖1-a⁻¹*z‖) 0 1 :=
    circleIntegrable_log_norm_meromorphicOn (fun z _ => by fun_prop)
  rw [← moment_log_inside hi, ← zero_add (moment (fun z => log ‖1-a⁻¹*z‖)), ← moment_const (log ‖a‖),
    ← moment_add (circleIntegrable_const _ _ _) hm]
  apply moment_sphere
  intro z hz
  have hw : z-a ≠ 0 := sub_ne_zero.mpr (by intro he; rw [he] at hz; linarith)
  have he : 1-a⁻¹*z = -(z-a)/a := by field_simp; ring
  rw [he, norm_div,norm_neg,log_div (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hp)]
  ring

end PriceOfLocality.Lower
