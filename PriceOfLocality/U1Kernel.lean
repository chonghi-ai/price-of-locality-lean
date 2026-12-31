import PriceOfLocality.U1Base

/-! The logarithmic attenuation. At zero the real logarithm has no
attenuation interpretation. Its use in sums below excludes lattice points. -/
noncomputable section
namespace PriceOfLocality.U1
open Real Set

def kernel (y : ℝ) : ℝ := -log (node y)

theorem node_tanh (y : ℝ) : node y = tanh (y/2) := by
  rw [node, tanh_eq]
  have ht : exp (-y) = exp (-(y/2)) / exp (y/2) := by
    rw [← exp_sub]
    congr 1
    ring
  rw [ht]
  field_simp

theorem node_pos {y : ℝ} (hy : 0 < y) : 0 < node y :=
  div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by positivity)

theorem node_zero : node 0 = 0 := by simp [node]

theorem node_neg (y : ℝ) : node (-y) = -node y := by
  rw [node, node, neg_neg, exp_neg]
  field_simp
  ring

theorem node_ne {y : ℝ} (hy : y ≠ 0) : node y ≠ 0 := by
  rcases lt_or_gt_of_ne hy with h|h
  · have hn := node_pos (neg_pos.mpr h)
    rw [node_neg] at hn
    exact (neg_pos.mp hn).ne
  · exact (node_pos h).ne'

theorem node_strictMono : StrictMono node := by
  intro a b hab
  have he := exp_lt_exp.mpr (neg_lt_neg hab)
  rw [node,node,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem kernel_neg (y : ℝ) : kernel (-y) = kernel y := by
  rw [kernel,kernel,node_neg,log_neg_eq_log]

theorem kernel_strictAnti : StrictAntiOn kernel (Ioi 0) := by
  intro a ha b _ hab
  exact neg_lt_neg (log_lt_log (node_pos ha) (node_strictMono hab))

theorem kernel_pos {y : ℝ} (hy : 0 < y) : 0 < kernel y :=
  neg_pos.mpr (log_neg (node_pos hy) ((node_tanh y).trans_lt (tanh_lt_one _)))

theorem kernel_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt kernel y := by
  have hc : ContinuousAt node y := by
    unfold node
    have h : ContinuousAt (fun t : ℝ => exp (-t)) y := Real.continuous_exp.continuousAt.comp (continuousAt_id.neg)
    have hcst : ContinuousAt (fun _ : ℝ => (1:ℝ)) y := continuousAt_const
    exact (hcst.sub h).div (hcst.add h) (by change 1 + exp (-y) ≠ 0; positivity)
  exact (hc.log (node_pos hy).ne').neg

/-- Scalar lower and upper bounds for the two omitted tails in Theorem 6.4. -/
theorem kernel_bounds {y : ℝ} (hy : 0 < y) :
    2*exp (-y) ≤ kernel y ∧ kernel y ≤ 2*exp (-y)/(1-exp (-(2*y))) := by
  let t := exp (-y)
  have ht : 0 < t := exp_pos _
  have hu : t < 1 := exp_lt_one_iff.mpr (by linarith)
  have hd : 0 < 1-t^2 := by nlinarith
  have ht2 : exp (-(2*y)) = t^2 := by
    dsimp [t]
    rw [sq,← exp_add]
    congr 1
    ring
  have he : U2.edgeRemainder t = 2*kernel y - 4*t := by
    change 2*(log (1+t) - log (1-t)) - 4*t = 2*(-log ((1-t)/(1+t))) - 4*t
    rw [log_div (by linarith) (by linarith)]
    ring
  obtain ⟨hl,hr⟩ := U2.edgeRemainder_bounds ht.le (le_refl _) hu
  rw [he] at hl hr
  rw [ht2]
  change 2*t ≤ kernel y ∧ kernel y ≤ 2*t/(1-t^2)
  refine ⟨by linarith only [hl],?_⟩
  rw [le_div_iff₀ hd]
  rw [div_mul_eq_mul_div,le_div_iff₀ hd] at hr
  linarith only [hr,pow_pos ht 3]

theorem kernel_le_csch {y : ℝ} (hy : 0 < y) : kernel y ≤ 1 / sinh y := by
  refine (kernel_bounds hy).2.trans_eq ?_
  rw [sinh_eq,show exp (-(2*y)) = exp (-y)^2 by rw [sq, ← exp_add]; congr 1; ring]
  have he := exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
  have hp := exp_pos (-y)
  have h : 0 < 1 - exp (-y)^2 := by nlinarith
  have hy' : 0 < exp y - exp (-y) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
  rw [div_eq_div_iff h.ne' (by positivity)]
  have h1 : exp y * exp (-y) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  linarith only [h1]

/-- A pair straddling the midpoint costs at least two midpoint terms. -/
theorem kernel_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * kernel ((a+b)/2) ≤ kernel a + kernel b := by
  let u := exp (-a)
  let v := exp (-b)
  let m := exp (-((a+b)/2))
  have hu : 0 < u := exp_pos _
  have hv : 0 < v := exp_pos _
  have hm' : 0 < m := exp_pos _
  have huv : u*v = m^2 := by
    dsimp [u,v,m]
    rw [sq,← exp_add, ← exp_add]
    congr 1
    ring
  have hle : 2*m ≤ u+v := by nlinarith [sq_nonneg (u-v)]
  have he : node a * node b ≤ node ((a+b)/2) ^ 2 := by
    change (1-u)/(1+u)*((1-v)/(1+v)) ≤ ((1-m)/(1+m))^2
    rw [div_mul_div_comm,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show (1-u)*(1-v) = 1 - (u+v) + m^2 by linarith only [huv],
      show (1+u)*(1+v) = 1 + (u+v) + m^2 by linarith only [huv]]
    linarith only [mul_le_mul_of_nonneg_right hle (show 0 ≤ 1 + m^2 by positivity)]
  have hlog := log_le_log (mul_pos (node_pos ha) (node_pos hb)) he
  rw [log_mul (node_pos ha).ne' (node_pos hb).ne',log_pow] at hlog
  norm_num at hlog
  unfold kernel
  linarith only [hlog]

end PriceOfLocality.U1
