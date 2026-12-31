import PriceOfLocality.V6Nodes
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Rescaling the divided difference by the positive middle exponential. -/
noncomputable section
namespace PriceOfLocality.Five
open Real Filter Set

def a : ℝ := (1-tp)*(1+tm)
def b : ℝ := 2*(tp-tm)
def c : ℝ := 2*(tp-1)
def scaled (β : ℝ) : ℝ :=
  (a*(exp (b*β)-1) + b*(exp (c*β)-1))/den

theorem a_pos : 0 < a :=
  mul_pos (sub_pos.mpr tp_upper) (by linarith [tm_lower])

theorem b_pos : 0 < b := mul_pos (by norm_num) (sub_pos.mpr nodes_lt)

theorem c_neg : c < 0 := mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr tp_upper)

theorem scaled_eq (β : ℝ) : scaled β = exp (2*β*tp) * phi β := by
  have h (t : ℝ) : exp (2*β*tp)*g β t = exp (2*(tp-t)*β) := by
    rw [g,← exp_add]
    ring_nf
  unfold scaled phi dd a b c
  rw [← mul_div_assoc, mul_add, mul_sub]
  simp only [← mul_assoc]
  have ht := h tp
  rw [sub_self,mul_zero,zero_mul,exp_zero] at ht
  apply congrArg (fun z : ℝ => z / den)
  linear_combination -((1-tp)*(1+tm)) * h tm + ((1-tm)*(1+tp)) * ht - (2*(tp-tm)) * h 1

theorem scaled_zero : scaled 0 = 0 := by simp [scaled]

theorem scaled_continuous : Continuous scaled := by unfold scaled; fun_prop

theorem scaled_derivative : HasDerivAt scaled (-2) 0 := by
  have ht (r : ℝ) : HasDerivAt (fun x : ℝ => exp (r*x) - 1) r 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul r).exp.sub_const 1)
  have h := (((ht b).const_mul a).add ((ht c).const_mul b)).div_const den
  have he : (a*b+b*c)/den = -2 := by
    rw [div_eq_iff den_pos.ne']
    unfold a b c den
    ring
  rw [he] at h
  exact h

theorem scaled_convex : StrictConvexOn ℝ univ scaled := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy l r hl hr hsum
  have aux (z : ℝ) (hz : z ≠ 0) :
      exp (z * (l*x + r*y)) < l * exp (z*x) + r * exp (z*y) := by
    rw [show z * (l*x+r*y) = l*(z*x)+r*(z*y) by ring]
    exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _)
      (fun he => hxy (mul_left_cancel₀ hz he)) hl hr hsum
  simp only [smul_eq_mul,scaled,← mul_div_assoc,← add_div]
  apply (div_lt_div_iff_of_pos_right den_pos).mpr
  linarith only [mul_lt_mul_of_pos_left (aux b b_pos.ne') a_pos,
    mul_lt_mul_of_pos_left (aux c c_neg.ne) b_pos, congrArg (fun x => (a+b)*x) hsum]

theorem scaled_top : Tendsto scaled atTop atTop := by
  apply tendsto_atTop.2
  intro y
  filter_upwards [eventually_ge_atTop ((y*den+b)/(a*b))] with x hx
  have hl := (div_le_iff₀ (mul_pos a_pos b_pos)).mp hx
  apply (le_div_iff₀ den_pos).mpr
  linarith only [hl,mul_le_mul_of_nonneg_left (add_one_le_exp (b*x)) a_pos.le,
    mul_pos b_pos (exp_pos (c*x))]

end PriceOfLocality.Five
