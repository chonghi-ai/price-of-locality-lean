import PriceOfLocality.C6Limit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Cell averages for bounded measurable periodic symbols. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real MeasureTheory Set

def symbol (n : ℝ → ℝ) : Prop :=
  Function.Periodic n (2*π) ∧ AEMeasurable n volume ∧ ∀ x, n x ∈ Icc (0:ℝ) 1

def four (n : ℝ → ℝ) (d : ℤ) : ℂ :=
  ((2 * π:ℝ):ℂ)⁻¹ * ∫ x in -π..π, (n x:ℂ) * charW d x

def dataK (n : ℝ → ℝ) : Cov := (four n, fun d => if d = 0 then 1 else 0)

def edge (N j : ℕ) := (2 * π * j - π) / N
def cell (n : ℝ → ℝ) {N : ℕ} (i : Fin N) :=
  ((N:ℝ)/(2*π)) * ∫ x in edge N i.val..edge N (i.val+1), n x

variable {N : ℕ} {n : ℝ → ℝ}

theorem char_cont (d : ℤ) : Continuous (charW d) := by
  unfold charW wave
  fun_prop

theorem char_periodic (d : ℤ) : Function.Periodic (charW d) (2*π) := by
  intro x
  have he : wave (2*π*d) = 1 := by
    apply Eq.trans _ (Complex.exp_int_mul_two_pi_mul_I d)
    unfold wave
    push_cast
    congr 1
    ring
  rw [charW,add_mul,wave_add,he,mul_one,charW]

theorem char_norm (d : ℤ) (x : ℝ) : ‖charW d x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem char_dist (d : ℤ) (x y : ℝ) : ‖charW d x - charW d y‖ ≤ |x-y| * |(d:ℝ)| := by
  have he : charW d x - charW d y = (wave ((x-y)*d) - 1)*charW d y := by
    rw [sub_mul,one_mul,charW,charW,← wave_add]
    ring_nf
  rw [he,norm_mul,char_norm,mul_one,wave,mul_comm _ Complex.I,← abs_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem symbol_integrable (hn : symbol n) (a b : ℝ) : IntervalIntegrable n volume a b := by
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound (by simp [Set.uIoc, Real.volume_Ioc])
    ((hn.2.1.mono_measure Measure.restrict_le_self).aestronglyMeasurable) 1
  exact Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (hn.2.2 x).1).trans_le (hn.2.2 x).2

theorem cell_length (N j : ℕ) : edge N (j+1) - edge N j = 2*π/N := by
  unfold edge
  push_cast
  ring

theorem cell_le (N j : ℕ) : edge N j ≤ edge N (j+1) := by
  rw [← sub_nonneg,cell_length]
  positivity

theorem cell_bounds (hn : symbol n) {a b : ℝ} (hb : ∀ x, n x ∈ Icc a b) (i : Fin N) :
    cell n i ∈ Icc a b := by
  have H (z : ℝ) : (N:ℝ)/(2*π) * (∫ _x in edge N i.val..edge N (i.val+1), z) = z := by
    have hp : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    rw [intervalIntegral.integral_const,cell_length,smul_eq_mul]
    field_simp
  constructor
  · apply (H a).symm.trans_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on (cell_le _ _) (continuous_const.intervalIntegrable _ _)
      (symbol_integrable hn _ _) (fun x _ => (hb x).1)
  · apply le_trans _ (H b).le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact intervalIntegral.integral_mono_on (cell_le _ _) (symbol_integrable hn _ _)
      (continuous_const.intervalIntegrable _ _) (fun x _ => (hb x).2)

theorem cell_mem (hn : symbol n) (i : Fin N) : cell n i ∈ Icc (0:ℝ) 1 :=
  cell_bounds hn hn.2.2 i

theorem cell_close (i : Fin N) {x : ℝ}
    (hx : x ∈ Icc (edge N i.val) (edge N (i.val+1))) : |angle i-x| ≤ π/N := by
  have hl : edge N i.val = angle i - π/N := by rw [edge,angle,sub_div]
  have hu : edge N (i.val+1) = angle i + π/N := by
    unfold edge angle
    push_cast
    ring
  rw [hl,hu] at hx
  exact abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩

end PriceOfLocality.Chain
