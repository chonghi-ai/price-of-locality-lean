import PriceOfLocality.U1Mono

/-! Lemma 6.2. Absolute convergence of the logarithm away from hℤ,
vanishing on hℤ, periodicity and the half-spacing maximum. -/
noncomputable section
namespace PriceOfLocality.U1
open Real Set

def grid (h w : ℝ) : ℝ := ∏' j : ℤ, |tanh ((w - j*h)/2)|

def cost (h w : ℝ) : ℝ := ∑' j : ℤ, kernel (w - j*h)

def OffGrid (h w : ℝ) : Prop := ∀ j : ℤ, w ≠ j*h

theorem grid_cell_sum {h w : ℝ} (hw : 0 < w) (hu : w < h) :
    HasSum (fun j : ℤ => kernel (w - j*h)) (ray h w + ray h (h-w)) := by
  have hh := hw.trans hu
  apply (Equiv.neg ℤ).hasSum_iff.mp
  apply HasSum.of_nat_of_neg_add_one
  · apply (kernel_ray_summable hw hh).hasSum.congr_fun
    intro j
    simp
  · apply (kernel_ray_summable (sub_pos.mpr hu) hh).hasSum.congr_fun
    intro j
    simp only [Function.comp_apply,Equiv.neg_apply,neg_neg,Int.cast_add,Int.cast_natCast,
      Int.cast_one]
    rw [show w - ((j:ℝ)+1)*h = - (h-w+j*h) by ring,kernel_neg]

theorem grid_cost_cell_min {h w : ℝ} (hw : 0 < w) (hu : w < h) :
    2*ray h (h/2) ≤ ray h w + ray h (h-w) := by
  have hh := hw.trans hu
  refine hasSum_le (fun j => ?_)
    ((kernel_ray_summable (show 0 < h/2 by positivity) hh).hasSum.mul_left 2)
    ((kernel_ray_summable hw hh).hasSum.add (kernel_ray_summable (sub_pos.mpr hu) hh).hasSum)
  have hz : 0 < h-w := sub_pos.mpr hu
  simpa only [show (w + (j:ℝ)*h + (h-w+j*h))/2 = h/2+j*h by ring] using
    kernel_pair (show 0 < w + (j:ℝ)*h by positivity) (show 0 < h-w+j*h by positivity)

/-- Translate to one open cell only after excluding the lattice. -/
theorem cost_data {h w : ℝ} (hh : 0 < h) (hw : OffGrid h w) :
    Summable (fun j : ℤ => kernel (w - j*h)) ∧ 2*ray h (h/2) ≤ cost h w := by
  let k : ℤ := ⌊w/h⌋
  have hl : (k:ℝ)*h ≤ w := (le_div_iff₀ hh).mp (Int.floor_le _)
  have h0 : 0 < w-k*h := sub_pos.mpr (lt_of_le_of_ne hl (hw k).symm)
  have h1 : w-k*h < h := by
    have he : w < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
    linarith only [he]
  have hs : HasSum (fun j : ℤ => kernel (w - j*h))
      (ray h (w-k*h) + ray h (h-(w-k*h))) := by
    apply (Equiv.addRight k).hasSum_iff.mp
    apply (grid_cell_sum h0 h1).congr_fun
    intro j
    change kernel (w - ((j+k:ℤ):ℝ)*h) = _
    rw [Int.cast_add]
    congr 1
    ring
  rw [cost,hs.tsum_eq]
  exact ⟨hs.summable,grid_cost_cell_min h0 h1⟩

theorem grid_hasProd {h w : ℝ} (hh : 0 < h) (hw : OffGrid h w) :
    HasProd (fun j : ℤ => |tanh ((w - j*h)/2)|) (exp (-(cost h w))) := by
  rw [cost,exp_eq_exp_ℝ]
  apply (cost_data hh hw).1.hasSum.neg.exp.congr_fun
  intro j
  simp only [Function.comp_apply,← exp_eq_exp_ℝ, kernel,neg_neg,← node_tanh]
  rw [← log_abs,exp_log (abs_pos.mpr (node_ne (sub_ne_zero.mpr (hw j))))]

theorem grid_pos {h w : ℝ} (hh : 0 < h) (hw : OffGrid h w) :
    0 < grid h w := by
  rw [grid,(grid_hasProd hh hw).tprod_eq]
  exact exp_pos _

theorem grid_hasProd_zero (h : ℝ) (k : ℤ) :
    HasProd (fun j : ℤ => |tanh ((k*h - j*h)/2)|) 0 := by
  apply hasProd_zero_of_exists_eq_zero
  exact ⟨k, by rw [← node_tanh,sub_self,node_zero,abs_zero]⟩

theorem grid_zero (h : ℝ) (k : ℤ) : grid h (k*h) = 0 :=
  (grid_hasProd_zero h k).tprod_eq

theorem grid_periodic (h : ℝ) : Function.Periodic (grid h) h := by
  intro w
  rw [grid,grid,← (Equiv.subRight (1:ℤ)).tprod_eq (fun j : ℤ => |tanh ((w-j*h)/2)|)]
  apply tprod_congr
  intro j
  rw [Equiv.subRight_apply,Int.cast_sub,Int.cast_one]
  ring_nf

theorem grid_le {h : ℝ} (hh : 0 < h) (w : ℝ) : grid h w ≤ ripple h := by
  by_cases hw : OffGrid h w
  · rw [grid,(grid_hasProd hh hw).tprod_eq,ripple_exp hh,exp_le_exp,neg_le_neg_iff]
    exact (cost_data hh hw).2
  · unfold OffGrid at hw
    push Not at hw
    obtain ⟨j,rfl⟩ := hw
    rw [grid_zero]
    exact (ripple_pos hh).le

theorem half_offGrid {h : ℝ} (hh : 0 < h) : OffGrid h (h/2) := by
  intro j he
  have hj : (j:ℝ) = 1/2 := mul_right_cancel₀ hh.ne' (by linarith only [he])
  have ha : (0:ℤ) < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  have hb : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  omega

theorem grid_half {h : ℝ} (hh : 0 < h) : grid h (h/2) = ripple h := by
  have hs := grid_cell_sum (show 0 < h/2 by positivity) (show h/2 < h by linarith)
  rw [grid,(grid_hasProd hh (half_offGrid hh)).tprod_eq,cost,hs.tsum_eq,
    show h-h/2 = h/2 by ring,ripple_exp hh,two_mul]

theorem grid_maximum {h : ℝ} (hh : 0 < h) :
    IsGreatest (range (grid h)) (ripple h) ∧ sSup (range (grid h)) = ripple h := by
  have hg : IsGreatest (range (grid h)) (ripple h) := by
    refine ⟨⟨_,grid_half hh⟩,?_⟩
    rintro _ ⟨w,rfl⟩
    exact grid_le hh w
  exact ⟨hg,hg.csSup_eq⟩

end PriceOfLocality.U1
