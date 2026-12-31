import PriceOfLocality.U1Kernel

/-! Absolutely convergent one-sided logarithmic sums. They control both
the infinite product and the errors after omitting one or both tails. -/
noncomputable section
namespace PriceOfLocality.U1
open Real Set

def ray (h y : ℝ) : ℝ := ∑' j : ℕ, kernel (y + j*h)

theorem kernel_ray_bound {x y h : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hh : 0 < h) (j : ℕ) :
    kernel (y + j*h) ≤ 2*exp (-y)/(1-exp (-(2*x))) * exp (-h)^j := by
  have hy := hx.trans_le hxy
  have hd : 0 < 1-exp (-(2*x)) := sub_pos.mpr <| exp_lt_one_iff.mpr (by linarith)
  have hj : 0 ≤ (j:ℝ)*h := by positivity
  refine (kernel_bounds (show 0 < y + j*h by positivity)).2.trans ?_
  calc
    _ ≤ 2*exp (-(y + j*h))/(1-exp (-(2*x))) :=
      div_le_div_of_nonneg_left (by positivity) hd
        (sub_le_sub_left (exp_le_exp.mpr (by linarith)) 1)
    _ = _ := by
      rw [← exp_nat_mul,show -(y + j*h) = -y + (j:ℝ)*(-h) by ring,exp_add]
      ring

theorem kernel_ray_summable {y h : ℝ} (hy : 0 < y) (hh : 0 < h) :
    Summable fun j : ℕ => kernel (y + j*h) := by
  refine Summable.of_nonneg_of_le (fun j => (kernel_pos (by positivity)).le)
    (kernel_ray_bound hy le_rfl hh) ?_
  exact (summable_geometric_of_lt_one (exp_pos (-h)).le
    (exp_lt_one_iff.mpr (by linarith))).mul_left _

theorem ray_bound {x y h : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hh : 0 < h) :
    ray h y ≤ 2*exp (-y)/(1-exp (-(2*x))) / (1-exp (-h)) := by
  have hg := (hasSum_geometric_of_lt_one (exp_pos (-h)).le
    (exp_lt_one_iff.mpr (by linarith))).mul_left (2*exp (-y)/(1-exp (-(2*x))))
  rw [ray,div_eq_mul_inv _ (1-exp (-h)),← hg.tsum_eq]
  exact (kernel_ray_summable (hx.trans_le hxy) hh).tsum_le_tsum
    (kernel_ray_bound hx hxy hh) hg.summable

theorem ray_antitone {x y h : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hh : 0 < h) :
    ray h y ≤ ray h x := by
  have hy := hx.trans_le hxy
  refine (kernel_ray_summable hy hh).tsum_le_tsum (fun n => ?_)
    (kernel_ray_summable hx hh)
  exact kernel_strictAnti.antitoneOn (show 0 < x + n*h by positivity)
    (show 0 < y + n*h by positivity) (add_le_add_left hxy _)

theorem half_summable {h : ℝ} (hh : 0 < h) :
    Summable fun j : ℕ => kernel (((j:ℝ)+1/2)*h) := by
  refine (kernel_ray_summable (show 0 < h/2 by positivity) hh).congr fun j => ?_
  congr 1
  ring

theorem ray_half {h : ℝ} :
    ray h (h/2) = ∑' j : ℕ, kernel (((j:ℝ)+1/2)*h) := by
  apply tsum_congr
  intro j
  congr 1
  ring

theorem ray_half_pos {h : ℝ} (hh : 0 < h) : 0 < ray h (h/2) := by
  rw [ray_half]
  exact (half_summable hh).tsum_pos (fun j => (kernel_pos (by positivity)).le) 0
    (kernel_pos (by positivity))

theorem ripple_product {h : ℝ} (hh : 0 < h) :
    HasProd (fun j : ℕ => node (((j:ℝ)+1/2)*h)^2) (exp (-(2*ray h (h/2)))) := by
  rw [ray_half, exp_eq_exp_ℝ]
  apply (((half_summable hh).hasSum.mul_left 2).neg.exp).congr_fun
  intro j
  simp only [Function.comp_apply, ← exp_eq_exp_ℝ, kernel, mul_neg, neg_neg]
  rw [two_mul, Real.exp_add, Real.exp_log (node_pos (by positivity)),sq]

theorem ripple_exp {h : ℝ} (hh : 0 < h) :
    ripple h = exp (-(2*ray h (h/2))) := (ripple_product hh).tprod_eq

end PriceOfLocality.U1
