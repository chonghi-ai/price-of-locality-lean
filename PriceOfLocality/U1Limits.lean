import PriceOfLocality.U1Mono
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Local uniform convergence on the positive half-line and the two
endpoint limits of the ripple. -/
noncomputable section
namespace PriceOfLocality.U1
open Real Set Filter Topology

theorem half_continuousAt {h : ℝ} (hh : 0 < h) :
    ContinuousAt (fun x => ray x (x/2)) h := by
  have ha : 0 < h/2 := by positivity
  have hc : ContinuousOn (fun x => ∑' j : ℕ, kernel (((j:ℝ)+1/2)*x)) (Ioi (h/2)) := by
    apply continuousOn_tsum (f := fun (j : ℕ) (x : ℝ) => kernel (((j:ℝ)+1/2)*x)) _
      (half_summable ha)
    · intro j x hx
      have hx' : 0 < x := ha.trans hx
      have h1 : 0 < ((j:ℝ)+1/2)*(h/2) := by positivity
      have h2 : 0 < ((j:ℝ)+1/2)*x := by positivity
      rw [Real.norm_eq_abs,abs_of_pos (kernel_pos h2)]
      exact (kernel_strictAnti h1 h2 (mul_lt_mul_of_pos_left hx (by positivity))).le
    · intro j
      refine continuousOn_of_forall_continuousAt fun x hx => ?_
      have hx' : 0 < x := ha.trans hx
      have h2 : 0 < ((j:ℝ)+1/2)*x := by positivity
      exact (kernel_continuousAt h2).comp (continuousAt_const.mul continuousAt_id)
  simp only [ray_half]
  exact hc.continuousAt (Ioi_mem_nhds (by linarith))

theorem ripple_continuousAt {h : ℝ} (hh : 0 < h) : ContinuousAt ripple h := by
  have hc := ((continuousAt_const.mul (half_continuousAt hh) :
    ContinuousAt (fun x => 2 * ray x (x/2)) h).neg.rexp)
  exact hc.congr (show ∀ᶠ t in 𝓝 h, exp (-(2*ray t (t/2))) = ripple t from by
    filter_upwards [Ioi_mem_nhds hh] with t ht
    exact (ripple_exp ht).symm)

theorem delta_continuous : ContinuousOn delta (Ioi 0) := by
  intro h hh
  have hc := (ripple_continuousAt hh).pow 2
  exact (hc.div (continuousAt_const.add hc) (by change 1 + ripple h ^ 2 ≠ 0; positivity)).continuousWithinAt

theorem ripple_le_node {h : ℝ} (hh : 0 < h) : ripple h ≤ node (h/2)^2 := by
  have hx : 0 < h/2 := by positivity
  have hl := (kernel_ray_summable hx hh).le_tsum 0
    (fun _ _ => (kernel_pos (by positivity)).le)
  simp only [Nat.cast_zero,zero_mul,add_zero] at hl
  change kernel (h/2) ≤ ray h (h/2) at hl
  rw [ripple_exp hh,← exp_log (sq_pos_of_pos (node_pos hx)),exp_le_exp,log_pow]
  norm_num
  unfold kernel at hl
  linarith

theorem ripple_zero_limit : Tendsto ripple (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt node 0 := by
    have he : ContinuousAt (fun t : ℝ => exp (-t)) 0 := continuousAt_id.neg.rexp
    have hcst : ContinuousAt (fun _ : ℝ => (1:ℝ)) 0 := continuousAt_const
    exact (hcst.sub he).div (hcst.add he) (by change 1 + exp (-0) ≠ 0; positivity)
  have ht : Tendsto (fun x : ℝ => node (x/2)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => x/2) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using (show Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) from tendsto_id).div_const 2
    simpa only [Function.comp_def,node_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ((hc.tendsto.comp hh).pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hx => (ripple_pos hx).le
  · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hx => ripple_le_node hx

theorem ripple_top_limit : Tendsto ripple atTop (𝓝 1) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero
  have he' : Tendsto (fun h : ℝ => exp (-(h/2))) atTop (𝓝 0) := by
    have half : Tendsto (fun h : ℝ => h/2) atTop atTop := by
      simpa only [id_eq, one_mul,mul_one, mul_comm,div_eq_mul_inv] using
        (tendsto_const_mul_atTop_of_pos (show (0:ℝ)<1/2 by norm_num)).2
          (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id)
    exact he.comp half
  have ht : Tendsto (fun h : ℝ => 2*exp (-(h/2))/(1-exp (-h))/(1-exp (-h))) atTop (𝓝 0) := by
    have hd := (tendsto_const_nhds (x := (1:ℝ))).sub he
    simpa using ((he'.const_mul 2).div hd (by norm_num)).div hd (by norm_num)
  have hr : Tendsto (fun h : ℝ => ray h (h/2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact (eventually_gt_atTop 0).mono fun _ hh => (ray_half_pos hh).le
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
      simpa only [show 2*(h/2) = h by ring] using
        ray_bound (show 0 < h/2 by positivity) le_rfl hh
  have he'' : Tendsto (fun h => exp (-(2*ray h (h/2)))) atTop (𝓝 1) := by
    simpa using (hr.const_mul 2).neg.rexp
  exact he''.congr' ((eventually_gt_atTop 0).mono fun _ hh => (ripple_exp hh).symm)

theorem delta_zero_limit : Tendsto delta (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ripple_zero_limit.pow 2
  simpa [delta] using h.div ((tendsto_const_nhds (x := (1:ℝ))).add h) (by norm_num)

theorem delta_top_limit : Tendsto delta atTop (𝓝 (1/2)) := by
  have h := ripple_top_limit.pow 2
  convert h.div ((tendsto_const_nhds (x := (1:ℝ))).add h) (by norm_num) using 2
  norm_num

end PriceOfLocality.U1
