import PriceOfLocality.LBase
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The modulus convention of (2.6). All analytic assertions are used on
the open unit interval only. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def compMod (s : ℝ) : ℝ := √(1-s^2)
def integrand (s t : ℝ) : ℝ := 1 / √(1 - s^2 * sin t ^ 2)
def K (s : ℝ) : ℝ := ∫ t in (0:ℝ)..π/2, integrand s t
def mu (s : ℝ) : ℝ := π * K (compMod s) / (2 * K s)

variable {s : ℝ}

theorem compMod_mem (hs : s ∈ Ioo (0:ℝ) 1) : compMod s ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hp,hu⟩ := hs
  exact ⟨sqrt_pos.mpr (by nlinarith), (sqrt_lt' one_pos).mpr (by nlinarith)⟩

theorem compMod_sq (hs : s ∈ Ioo (0:ℝ) 1) : compMod s ^ 2 = 1-s^2 := by
  obtain ⟨hp,hu⟩ := hs
  exact sq_sqrt (by nlinarith)

theorem compMod_twice (hs : s ∈ Ioo (0:ℝ) 1) : compMod (compMod s) = s := by
  change √(1 - compMod s ^ 2) = s
  rw [compMod_sq hs,sub_sub_cancel,sqrt_sq hs.1.le]

theorem radicand_lower (s t : ℝ) : 1-s^2 ≤ 1-s^2 * sin t ^ 2 := by
  have ha : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
  exact sub_le_sub_left (mul_le_of_le_one_right (sq_nonneg _) ha) _

theorem root_pos (hs : s ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    0 < √(1-s^2 * sin t ^ 2) :=
  (compMod_mem hs).1.trans_le (sqrt_le_sqrt (radicand_lower s t))

theorem integrand_cont (hs : s ∈ Ioo (0:ℝ) 1) : Continuous (integrand s) := by
  unfold integrand
  exact continuous_const.div (by fun_prop) (fun t => (root_pos hs t).ne')

theorem K_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < K s :=
  intervalIntegral.integral_pos (half_pos pi_pos) (integrand_cont hs).continuousOn
    (fun t _ => (one_div_pos.mpr (root_pos hs t)).le)
    ⟨0, left_mem_Icc.mpr (half_pos pi_pos).le, one_div_pos.mpr (root_pos hs 0)⟩

theorem K_cont : ContinuousOn K (Ioo (0:ℝ) 1) := by
  let f : Ioo (0:ℝ) 1 → ℝ → ℝ := fun u t => integrand u t
  have hc : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f integrand
    exact continuous_const.div (by fun_prop) (fun p => (root_pos p.1.property p.2).ne')
  exact continuousOn_iff_continuous_restrict.mpr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (π/2))

theorem mu_cont : ContinuousOn mu (Ioo (0:ℝ) 1) := by
  have hc : Continuous compMod := by unfold compMod; fun_prop
  exact (continuousOn_const.mul (K_cont.comp hc.continuousOn fun _ h => compMod_mem h)).div
    (continuousOn_const.mul K_cont) (fun _ h => (mul_pos two_pos (K_pos h)).ne')

theorem mu_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < mu s :=
  div_pos (mul_pos pi_pos (K_pos (compMod_mem hs))) (mul_pos two_pos (K_pos hs))

theorem mu_dual (hs : s ∈ Ioo (0:ℝ) 1) :
    mu s * mu (compMod s) = π^2/4 := by
  unfold mu
  rw [compMod_twice hs]
  have h := K_pos hs
  have hc := K_pos (compMod_mem hs)
  field_simp
  norm_num

theorem K_upper (hs : s ∈ Ioo (0:ℝ) 1) :
    K s ≤ π/(2 * compMod s) := by
  calc
    K s ≤ ∫ _ in (0:ℝ)..π/2, 1 / compMod s :=
      intervalIntegral.integral_mono_on (half_pos pi_pos).le
        ((integrand_cont hs).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        fun t _ => one_div_le_one_div_of_le (compMod_mem hs).1
          (sqrt_le_sqrt (radicand_lower s t))
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

end PriceOfLocality.Ell
