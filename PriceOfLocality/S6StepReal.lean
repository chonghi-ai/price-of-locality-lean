import PriceOfLocality.S6Mu

/-! Two real maps for the separation recursion. The first folds the
interval and the second sends the range [0,v] into [-√d(v),√d(v)]. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def foldArg (u x : ℝ) := (x^2+u) / ((1+u)*x)

variable {r v : ℝ}

theorem ascend_eq (hr : r ∈ Ioo (0:ℝ) 1) :
    r*(1+descend r) = 2*√(descend r) := by
  have hp := (descend_mem hr).1
  have hh := hr.1
  apply (sq_eq_sq₀ (by positivity : 0 ≤ r*(1+descend r))
    (by positivity : 0 ≤ 2*√(descend r))).mp
  rw [mul_pow, mul_pow, sq_sqrt hp.le, descend_sq hr]
  norm_num

theorem fold_mem (hr : r ∈ Ioo (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc (descend r) 1) : foldArg (descend r) x ∈ Icc r 1 := by
  have hu := (descend_mem hr).1
  have hx' := hu.trans_le hx.1
  have hp : 0 < (1+descend r)*x := by positivity
  rw [foldArg,mem_Icc,le_div_iff₀ hp,div_le_one hp]
  constructor
  · rw [←mul_assoc,ascend_eq hr]
    nlinarith [sq_nonneg (x-√(descend r)),sq_sqrt hu.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]

theorem fold_value (hv : v ∈ Ioo (0:ℝ) 1)
    {y : ℝ} (hy : y ∈ Icc 0 v) :
    0 < 1-√(descend v)*y ∧ ((y-√(descend v))/(1-√(descend v)*y))^2 ≤ descend v := by
  have hd := descend_mem hv
  let c := √(descend v)
  have hc : 0 < c := sqrt_pos.mpr hd.1
  have hc' : c < 1 := (sqrt_lt' one_pos).mpr (by simpa using hd.2)
  have hm := hy.2.trans_lt hv.2
  have he : c^2 = descend v := sq_sqrt hd.1.le
  have hp := sub_pos.mpr ((mul_le_of_le_one_right hc.le hm.le).trans_lt hc')
  have hlo : -(c*(1-c*y)) ≤ y-c := by
    have hd' : c^2 ≤ 1 := he.le.trans hd.2.le
    linarith only [mul_le_of_le_one_left hy.1 hd']
  have hhi : y-c ≤ c*(1-c*y) := by
    have h := (mul_le_mul_of_nonneg_right hy.2
       (by linarith [hd.1] : 0 ≤ 1+descend v)).trans_eq (ascend_eq hv)
    change y*(1+descend v) ≤ 2*c at h
    rw [←he] at h
    linarith only [h]
  refine ⟨hp,?_⟩
  refine le_trans (sq_le_sq.mpr ?_) he.le
  rw [abs_of_pos hc,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact abs_le.mpr ⟨hlo,hhi⟩

end PriceOfLocality.Ell
