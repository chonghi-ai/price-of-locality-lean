import PriceOfLocality.V6Pair
import PriceOfLocality.P6Translate

/-! Explicit support {0,1} amplitudes, also valid if one half-endpoint
is zero. The vacuum/one-particle matrix entry detects a nonscalar jump. -/
noncomputable section
namespace PriceOfLocality.Five
open Real RingCAR Finset

def two (x y : ℝ) : Fin (1+1) → ℂ := fun i => if i.val = 0 then x else y

theorem two_ampl (x y t : ℝ) : ampl (two x y) t = x + (y:ℂ)*wave t := by
  rw [ampl,Fin.sum_univ_two]
  simp [two,wave]

theorem two_rate (x y t : ℝ) :
    linRate (two x y) t = x^2+y^2+2*x*y*cos t := by
  have hw : Complex.normSq (wave t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,wave,Complex.norm_exp_ofReal_mul_I,one_pow]
  rw [linRate,two_ampl,add_comm,Complex.normSq_add,Complex.normSq_mul,hw,
    Complex.normSq_ofReal,Complex.normSq_ofReal,Complex.conj_ofReal,
    Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.re_ofReal_mul,
    wave,Complex.exp_ofReal_mul_I_re]
  ring

theorem ramp_realized {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ u : Fin (1+1) → ℂ, ∀ t : ℝ, linRate u t = ramp p q (cos t) := by
  let x := √(2*p)
  let y := √(2*q)
  have hx : x^2 = 2*p := sq_sqrt (by positivity)
  have hy : y^2 = 2*q := sq_sqrt (by positivity)
  refine ⟨two ((y+x)/2) ((y-x)/2),fun t => ?_⟩
  rw [two_rate,ramp]
  linear_combination (1-cos t)/2 * hx + (1+cos t)/2 * hy

theorem lin_nonscalar {u : Fin (1+1) → ℂ} (h : 0 < linRate u 0) :
    ¬ ∃ z : ℂ, lin u (0:Fin 5) = z • (1:Op 5) := by
  let vac : Config 5 := fun _ => false
  have hn : vac ≠ flipAt 0 vac := by
    intro he
    have h0 := congrFun he 0
    rw [flipAt_self] at h0
    contradiction
  have he : lin u (0:Fin 5) vac (flipAt 0 vac) =
      coeff (0:Fin 5) 0 * (ampl u 0 * jwSign 0 vac) := by
    rw [lin_fourier,mix,Matrix.sum_apply,sum_eq_single (0:Fin 5)]
    · simp [Matrix.smul_apply,ann_apply,angle,vac]
    · intro j _ hj
      have hj' : flipAt 0 vac ≠ flipAt j vac := by
        intro eq
        have h0 := congrFun eq 0
        rw [flipAt_self,flipAt_other (Ne.symm hj)] at h0
        contradiction
      simp only [Matrix.smul_apply,ann_apply,if_neg hj',smul_zero]
    · simp
  have hu : ampl u 0 ≠ 0 := by
    intro e
    simp [linRate,e] at h
  have hc : coeff (0:Fin 5) 0 ≠ 0 := by
    rw [coeff]
    exact div_ne_zero (Complex.exp_ne_zero _) (by norm_num)
  rintro ⟨z,hz⟩
  apply mul_ne_zero hc (mul_ne_zero hu (jwSign_ne _ _))
  rw [← he,hz,Matrix.smul_apply,Matrix.one_apply,if_neg hn,smul_zero]

end PriceOfLocality.Five
