import PriceOfLocality.F6Squares
import PriceOfLocality.FDFTOrtho
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Rational parametrization of the unit circle away from −1. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real ComplexConjugate
open Complex (I)

def cayA (t : ℝ) : ℂ := 1+I*t
def cayB (t : ℝ) : ℂ := 1-I*t

theorem cayB_norm (t : ℝ) : Complex.normSq (cayB t) = 1+t^2 := by
  simp [Complex.normSq_apply,cayB,Complex.mul_im,pow_two]

theorem cayB_ne (t : ℝ) : cayB t ≠ 0 :=
  Complex.normSq_pos.mp (by rw [cayB_norm]; positivity)

theorem cay_prod (t : ℝ) : cayA t * cayB t = ((1+t^2:ℝ):ℂ) := by
  have e : cayA t = conj (cayB t) := by simp [cayA,cayB]
  rw [e,← Complex.normSq_eq_conj_mul_self,cayB_norm]

theorem wave_arctan (t : ℝ) :
    wave (arctan t) = cayA t / (√(1+t^2):ℂ) := by
  rw [wave,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    cos_arctan,sin_arctan,cayA,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_one]
  ring

theorem wave_cay (t : ℝ) :
    wave (2*arctan t) * cayB t = cayA t := by
  rw [two_mul,wave_add,wave_arctan,← pow_two,div_pow,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),← cay_prod,div_mul_eq_mul_div]
  have h : cayA t * cayB t ≠ 0 := by
    rw [cay_prod]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [div_eq_iff h]
  ring

theorem wave_cay_pow (t : ℝ) (k : ℕ) :
    cayA t^(2*k) = ((1+t^2:ℝ):ℂ)^k * wave (k*(2*arctan t)) := by
  rw [mul_comm (k:ℝ),wave_pow,← mul_pow,pow_mul,← cay_prod]
  congr 1
  rw [mul_assoc,mul_comm (cayB t),wave_cay,pow_two]

end PriceOfLocality.RingCAR
