import PriceOfLocality.EllBase
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Direct integral estimate for (5.8). Reverse the angular variable and
integrate the elementary lower bound over [0,1] only. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set MeasureTheory Filter

variable {s r : ℝ}

theorem aux_root (hs : 0 < s) (r u : ℝ) :
    √(1 + (u*r/s)^2) = √(s^2+r^2*u^2)/s := by
  rw [show 1+(u*r/s)^2 = (s^2+r^2*u^2)/s^2 by field_simp,
    sqrt_div (by positivity), sqrt_sq hs.le]

theorem aux_integral (hs : 0 < s) (hr : 0 < r) :
    (∫ u in (0:ℝ)..1, 1/√(s^2+r^2*u^2)) = arsinh (r/s) / r := by
  have hd (u : ℝ) :
      HasDerivAt (fun x => arsinh (x*r/s) / r) (1/√(s^2+r^2*u^2)) u := by
    have h := (((hasDerivAt_arsinh (u*r/s)).comp u
      (((hasDerivAt_id' u).mul_const r).div_const s)).div_const r)
    rw [aux_root hs] at h
    convert h using 1
    field_simp
  have hc : Continuous (fun u : ℝ => 1 / √(s^2+r^2*u^2)) :=
    continuous_const.div (by fun_prop) (fun u => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  simp

theorem comp_lower (hs : s ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    1/√(s^2+(compMod s)^2*u^2) ≤ integrand (compMod s) (π/2-u) := by
  apply one_div_le_one_div_of_le (root_pos (compMod_mem hs) _)
  apply sqrt_le_sqrt
  rw [sin_pi_div_two_sub, cos_sq']
  have h : sin u ^ 2 ≤ u^2 := sq_le_sq.mpr abs_sin_le_abs
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (compMod s))
  linarith [compMod_sq hs]

theorem K_lower (hs : s ∈ Ioo (0:ℝ) 1) :
    arsinh (compMod s / s) / compMod s ≤ K (compMod s) := by
  have hp := hs.1
  have hsc := compMod_mem hs
  have hfc := integrand_cont hsc
  have hc : Continuous (fun u : ℝ => integrand (compMod s) (π/2-u)) :=
    hfc.comp (continuous_const.sub continuous_id)
  have hg : Continuous (fun u : ℝ => 1 / √(s^2+(compMod s)^2*u^2)) :=
    continuous_const.div (by fun_prop) (fun u => by positivity)
  calc
    _ = ∫ u in (0:ℝ)..1, 1 / √(s^2+(compMod s)^2*u^2) := (aux_integral hp hsc.1).symm
    _ ≤ ∫ u in (0:ℝ)..1, integrand (compMod s) (π/2-u) :=
      intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) fun u _ => comp_lower hs u
    _ ≤ ∫ u in (0:ℝ)..π/2, integrand (compMod s) (π/2-u) :=
      intervalIntegral.integral_mono_interval le_rfl zero_le_one (by linarith [pi_gt_three])
        (Eventually.of_forall fun u => (one_div_pos.mpr (root_pos hsc (π/2-u))).le)
        (hc.intervalIntegrable _ _)
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]; rfl

theorem muLog : Lower.muLog mu := by
  intro s hs hu
  have hm : s ∈ Ioo (0:ℝ) 1 := ⟨hs,hu⟩
  have hr := (compMod_mem hm).1
  have ha : arsinh (compMod s / s) = log ((1+compMod s)/s) := by
    have h := aux_root hs (compMod s) 1
    rw [one_mul, compMod_sq hm, one_pow, mul_one, add_sub_cancel, sqrt_one] at h
    rw [arsinh,h,←add_div,add_comm]
  have hlog : 0 < log (1/s) := log_pos ((one_lt_div hs).mpr hu)
  have h1 : log (1/s) / compMod s ≤ K (compMod s) := by
    refine le_trans ?_ (K_lower hm)
    rw [ha]
    exact div_le_div_of_nonneg_right (log_le_log (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hs.le)) hr.le
  unfold mu
  rw [le_div_iff₀ (mul_pos two_pos (K_pos hm))]
  calc
    _ ≤ log (1/s) * (2 * (π/(2*compMod s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (K_upper hm) (by norm_num)) hlog.le
    _ = π * (log (1/s) / compMod s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 pi_pos.le

end PriceOfLocality.Ell
