import PriceOfLocality.LBase
import Mathlib.Analysis.Complex.MeanValue

/-! Real logarithmic averages and their complex first moments. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real ComplexConjugate Metric MeasureTheory Set Filter

def moment (f : ℂ → ℝ) : ℂ := circleAverage (fun z => f z • conj z) 0 1

theorem circle_weight {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1) :
    CircleIntegrable (fun z => f z • conj z) 0 1 := by
  rw [circleIntegrable_def] at *
  exact hf.smul_continuousOn (g := fun t => conj (circleMap 0 1 t)) (by fun_prop)

theorem moment_add {f g : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    (hg : CircleIntegrable g 0 1) :
    moment (fun z => f z + g z) = moment f + moment g := by
  simp only [moment,add_smul]
  exact circleAverage_fun_add (circle_weight hf) (circle_weight hg)

theorem moment_sub {f g : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    (hg : CircleIntegrable g 0 1) :
    moment (fun z => f z - g z) = moment f - moment g := by
  simp only [moment,sub_smul]
  exact circleAverage_fun_sub (circle_weight hf) (circle_weight hg)

theorem conj_avg {f : ℂ → ℂ} (hf : CircleIntegrable f 0 1) :
    circleAverage (fun z => conj (f z)) 0 1 = conj (circleAverage f 0 1) :=
  Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hf

theorem unit_mean {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1)) :
    circleAverage f 0 1 = f 0 := by
  apply DiffContOnCl.circleAverage
  simpa only [abs_one] using hf.diffContOnCl_ball (Subset.refl _)

theorem moment_const (a : ℝ) : moment (fun _ => a) = 0 := by
  have h := conj_avg (f := fun z => z) (ContinuousOn.circleIntegrable zero_le_one continuousOn_id)
  rw [unit_mean (f := fun z => z) differentiableOn_id] at h
  rw [moment, circleAverage_fun_smul, h, map_zero, smul_zero]

theorem moment_eq {f g : ℂ → ℝ} (h : f =ᶠ[codiscreteWithin (sphere 0 |(1:ℝ)|)] g) :
    moment f = moment g := by
  refine circleAverage_congr_codiscreteWithin ?_ one_ne_zero
  filter_upwards [h] with z hz
  exact congrArg (fun x : ℝ => x • conj z) hz

theorem moment_sphere {f g : ℂ → ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → f z = g z) :
    moment f = moment g := by
  apply circleAverage_congr_sphere
  intro z hz
  dsimp
  rw [h z (by simpa [mem_sphere] using hz)]

theorem moment_bound {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    (h : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ f z) :
    ‖moment f‖ ≤ circleAverage f 0 1 := by
  rw [moment,circleAverage,circleAverage,norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr two_pi_pos), smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr two_pi_pos).le
  refine intervalIntegral.norm_integral_le_of_norm_le two_pi_pos.le ?_ hf
  filter_upwards with θ _
  have hn : ‖circleMap 0 1 θ‖ = 1 := by simp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h _ hn), Complex.norm_conj, hn, mul_one]

theorem moment_upper {f : ℂ → ℝ} (hf : CircleIntegrable f 0 1)
    {a : ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → f z ≤ a) :
    ‖moment f‖ ≤ a - circleAverage f 0 1 := by
  have hc := circleIntegrable_const a 0 1
  have hs : CircleIntegrable (fun z => a - f z) 0 1 := by
    simpa only [sub_eq_add_neg] using hc.add hf.neg
  have he := moment_bound hs (fun z hz => sub_nonneg.mpr (h z hz))
  rw [moment_sub hc hf,moment_const,zero_sub,norm_neg,circleAverage_fun_sub hc hf,
      circleAverage_const] at he
  exact he

theorem unit_except (w : ℂ) :
    ∀ᶠ z in codiscreteWithin (sphere (0:ℂ) |(1:ℝ)|), z ≠ w :=
  codiscreteWithin.mono (subset_univ _) (Set.finite_singleton w).compl_mem_codiscrete

end PriceOfLocality.Lower
