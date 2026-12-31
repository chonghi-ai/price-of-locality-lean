import PriceOfLocality.S6Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! A real change of angle for the descending Landen transformation. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def phiSin (u x : ℝ) := (1+u)*sin x / (1+u*sin x^2)
def phi (u x : ℝ) := arcsin (phiSin u x)
def phiSpeed (u x : ℝ) := (1+u)*(1-u*sin x^2)/((1+u*sin x^2)*√(1-u^2*sin x^2))

variable {u x : ℝ}

theorem phiDen (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) : 0 < 1+u*sin x^2 :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg hu.1.le (sq_nonneg _))

theorem phiNum (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) : 0 < 1-u*sin x^2 :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hu.1.le
    (by linarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)] : sin x^2 ≤ 1)) hu.2)

theorem phi_bound (hu : u ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) (π/2)) :
    0 ≤ phiSin u x ∧ phiSin u x ≤ 1 := by
  have hp := hu.1
  have hh := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  constructor
  · exact div_nonneg (by positivity) (phiDen hu x).le
  · rw [phiSin,div_le_one (phiDen hu x)]
    have ht := mul_le_of_le_one_right hp.le (sin_le_one x)
    nlinarith [mul_nonneg (sub_nonneg.mpr (sin_le_one x))
      (sub_nonneg.mpr (ht.trans hu.2.le))]

theorem phi_cos (hu : u ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : 0 < cos x) :
    √(1-phiSin u x ^ 2) = cos x * √(1-u^2*sin x^2) / (1+u*sin x^2) := by
  have hd := phiDen hu x
  have hr := root_pos hu x
  have h : 1-phiSin u x ^ 2 = (cos x * √(1-u^2*sin x^2) / (1+u*sin x^2))^2 := by
    rw [div_pow,mul_pow,sq_sqrt (Real.sqrt_pos.mp hr).le,cos_sq',phiSin]
    field_simp
    ring
  rw [h,sqrt_sq (by positivity)]

theorem phi_deriv (hu : u ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) (π/2)) :
    HasDerivAt (phi u) (phiSpeed u x) x := by
  have hc := cos_pos_of_mem_Ioo (show x ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hx.1,pi_pos],hx.2⟩)
  have hr := root_pos hu x
  have hd := phiDen hu x
  have hq := phi_cos hu hc
  have h : 0 < √(1-phiSin u x ^ 2) := by rw [hq]; positivity
  have hab := Real.sqrt_pos.mp h
  have hg : HasDerivAt (phiSin u)
      (((1+u)*cos x*(1+u*sin x^2)-(1+u)*sin x*(u*(2*sin x*cos x)))/(1+u*sin x^2)^2) x := by
    have ht := ((hasDerivAt_sin x).const_mul (1+u)).div
      ((((hasDerivAt_sin x).pow 2).const_mul u).const_add 1) hd.ne'
    convert ht using 1
    norm_num
  have hf := (hasDerivAt_arcsin (show phiSin u x ≠ -1 by intro h; rw [h] at hab; norm_num at hab)
    (by intro h; rw [h] at hab; norm_num at hab)).comp x hg
  convert hf using 1
  rw [hq,phiSpeed]
  field_simp
  ring

theorem phi_cont (hu : u ∈ Ioo (0:ℝ) 1) : Continuous (phi u) :=
  continuous_arcsin.comp (Continuous.div (by fun_prop) (by fun_prop)
    (fun x => (phiDen hu x).ne'))

theorem phiSpeed_cont (hu : u ∈ Ioo (0:ℝ) 1) : Continuous (phiSpeed u) := by
  unfold phiSpeed
  exact Continuous.div (by fun_prop) (by fun_prop)
    (fun x => mul_ne_zero (phiDen hu x).ne' (root_pos hu x).ne')

end PriceOfLocality.Ell
