import PriceOfLocality.U1Grid

/-! The two discarded tails in Theorem 6.4. Only lattice-free points
enter the comparison of logarithms. -/
noncomputable section
namespace PriceOfLocality.U1
open Real Finset

def retained (h w : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, kernel (w - ((j:ℝ)+1)*h)

/-- The full attenuation splits into two omitted rays, one occurrence of
the central root, and the positive-index retained nodes. -/
theorem split_cost {h w : ℝ} (k : ℕ) (hh : 0 < h) (hw : 0 ≤ w)
    (hk : w < ((k:ℝ)+1)*h) :
    cost h w = kernel w + retained h w k + ray h (((k:ℝ)+1)*h-w) + ray h (w+h) := by
  have ha := kernel_ray_summable (sub_pos.mpr hk) hh
  have hb := kernel_ray_summable (show 0 < w+h by positivity) hh
  have hshift : ∀ j : ℕ, kernel (((k:ℝ)+1)*h-w+j*h) =
      kernel (w - ((j+(k+1):ℕ):ℝ)*h) := by
    intro j
    rw [← kernel_neg (((k:ℝ)+1)*h-w+j*h)]
    congr 1
    push_cast
    ring
  have hs : Summable fun j : ℕ => kernel (w - (j:ℝ)*h) :=
    (summable_nat_add_iff (k+1)).mp (ha.congr hshift)
  have hs' := hs.sum_add_tsum_nat_add (k+1)
  rw [← tsum_congr hshift,sum_range_succ'] at hs'
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,sub_zero] at hs'
  have hc : cost h w = (∑' j : ℕ, kernel (w - (j:ℝ)*h)) + ray h (w+h) := by
    apply HasSum.tsum_eq
    apply HasSum.of_nat_of_neg_add_one
    · apply hs.hasSum.congr_fun
      intro j
      simp
    · apply hb.hasSum.congr_fun
      intro j
      push_cast
      congr 1
      ring
  rw [hc,← hs',retained,ray,ray]
  ring

/-- The repeated roots at the left endpoint dominate the entire lower ray. -/
theorem ray_compensated {h w : ℝ} {N : ℕ} (hh : 0 < h) (hw : 0 < w)
    (hnu : exp (-h)/((1-exp (-h))*(1-exp (-(2*h)))) ≤ (N:ℝ)-1) :
    ray h (w+h) ≤ ((N:ℝ)-1)*kernel w := by
  have hp : 0 < 1-exp (-h) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hp' : 0 < 1-exp (-(2*h)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hn : 0 ≤ (N:ℝ)-1 := le_trans (by positivity) hnu
  calc
    _ ≤ 2*exp (-(w+h))/(1-exp (-(2*h)))/(1-exp (-h)) :=
      ray_bound hh (by linarith) hh
    _ = (exp (-h)/((1-exp (-h))*(1-exp (-(2*h))))) * (2*exp (-w)) := by
      rw [neg_add,exp_add]
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ ≤ _ := mul_le_mul hnu (kernel_bounds hw).1 (by positivity) hn

/-- The geometric tail above the retained nodes. -/
theorem ray_truncation {h y D : ℝ} (hh : 0 < h) (hD : 0 < D) (hy : D ≤ y) :
    2*ray h y ≤ 2/(sinh D * (1-exp (-h))) := by
  have he : 2*exp (-D)/(1-exp (-(2*D))) = 1/sinh D := by
    rw [sinh_eq,show exp (-(2*D)) = exp (-D)^2 by rw [sq, ← exp_add]; congr 1; ring]
    have hl := exp_lt_one_iff.mpr (neg_lt_zero.mpr hD)
    have hp := exp_pos (-D)
    have hd : 0 < 1 - exp (-D)^2 := by nlinarith
    have hd' : 0 < exp D - exp (-D) := sub_pos.mpr (exp_lt_exp.mpr (by linarith))
    rw [div_eq_div_iff hd.ne' (by positivity)]
    have h1 : exp D * exp (-D) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith only [h1]
  have ht := (ray_antitone hD hy hh).trans (ray_bound hD le_rfl hh)
  rw [he] at ht
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by simp only [div_eq_mul_inv,mul_inv]; ring)

/-- Away from zeros the truncation has the required logarithmic cost. -/
theorem tail_cost {N k : ℕ} {h D w δ : ℝ} (hh : 0 < h) (hD : 0 < D)
    (hnu : exp (-h) / ((1-exp (-h))*(1-exp (-(2*h)))) ≤ (N:ℝ)-1)
    (hpad : 2 / (sinh D * (1-exp (-h))) ≤ -log (ripple h ^ 2) - log ((1-δ)/δ))
    (hw : 0 ≤ w) (hk : w + D ≤ ((k:ℝ)+1)*h) (ho : OffGrid h w) :
    log ((1-δ)/δ) ≤ 2*((N:ℝ)*kernel w + retained h w k) := by
  have hw' : 0 < w := lt_of_le_of_ne hw (Ne.symm (by simpa using ho 0))
  have hc := (cost_data hh ho).2
  rw [split_cost k hh hw (by linarith only [hk,hD])] at hc
  have hl := ray_compensated hh hw' hnu
  have hu := ray_truncation hh hD (show D ≤ ((k:ℝ)+1)*h-w by linarith only [hk])
  rw [log_pow,ripple_exp hh,log_exp] at hpad
  push_cast at hpad
  linarith only [hc,hl,hu,hpad]

end PriceOfLocality.U1
