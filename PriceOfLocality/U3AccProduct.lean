import PriceOfLocality.U3AccBounds

/-! The physical product and its logarithmic lattice representation.
A lattice point in the band is a retained zero by the strict padding. -/
noncomputable section
namespace PriceOfLocality.U1
open Real Finset

def finiteGrid (N k : ℕ) (h w : ℝ) : ℝ :=
  (node w ^ 2)^N * ∏ j ∈ range k, node (w - ((j:ℝ)+1)*h)^2

theorem ratio_node {x Z : ℝ} (hx : 0 < x) (hZ : 0 < Z) (y : ℝ) :
    ((Z*exp y - x)/(Z*exp y+x))^2 = node (log (x/Z)-y)^2 := by
  have he : exp (-(log (x/Z)-y)) = Z*exp y/x := by
    rw [neg_sub,exp_sub,exp_log (div_pos hx hZ)]
    field_simp
  have hn : node (log (x/Z)-y) = -((Z*exp y - x)/(Z*exp y+x)) := by
    rw [node,he]
    field_simp
    ring
  rw [hn,neg_sq]

theorem ratio_grid {N k : ℕ} {h x : ℝ} (hN : 1 ≤ N) (hh : 0 < h) (hx : 0 < x) :
    U2.edgeProduct (U2.coreZeros N k h) x =
      finiteGrid N k h (log (x / U2.coreZ N k h)) := by
  have hZ := U2.coreZ_positive hN k hh
  rw [U2.edgeProduct,U2.coreZeros,Multiset.map_add,Multiset.prod_add,
    Multiset.map_replicate,Multiset.prod_replicate,Multiset.map_map,← Finset.prod_eq_multiset_prod]
  have h0 := ratio_node hx hZ 0
  rw [exp_zero,mul_one,sub_zero] at h0
  simp only [finiteGrid,h0,Function.comp_apply,ratio_node hx hZ]

theorem finite_grid_zero {N k : ℕ} {h w : ℝ} (hN : 1 ≤ N) (hh : 0 < h)
    (hw : 0 ≤ w) (hk : w < ((k:ℝ)+1)*h) (ho : ¬ OffGrid h w) :
    finiteGrid N k h w = 0 := by
  unfold OffGrid at ho
  push Not at ho
  obtain ⟨j,hj⟩ := ho
  have hj₁ : 0 ≤ j := by
    have h : (0:ℝ) ≤ j := nonneg_of_mul_nonneg_left (hj ▸ hw) hh
    exact_mod_cast h
  have hj₂ : j < (k:ℤ)+1 := by
    have h : (j:ℝ) < (k:ℝ)+1 := (mul_lt_mul_iff_left₀ hh).mp (hj ▸ hk)
    exact_mod_cast h
  unfold finiteGrid
  rcases eq_or_lt_of_le hj₁ with h|h
  · rw [← h,Int.cast_zero,zero_mul] at hj
    rw [hj,node_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_pow (by omega : N ≠ 0),zero_mul]
  · have hmem : j.toNat-1 ∈ range k := mem_range.mpr (by omega)
    have he : ((j.toNat-1:ℕ):ℝ)+1 = (j:ℝ) := by
      exact_mod_cast (show ((j.toNat-1:ℕ):ℤ)+1 = j by omega)
    rw [Finset.prod_eq_zero hmem (by rw [he,← hj,sub_self,node_zero]; norm_num),mul_zero]

theorem node_exp {y : ℝ} (hy : y ≠ 0) : node y ^ 2 = exp (-(2*kernel y)) := by
  rw [kernel,mul_neg,neg_neg,two_mul,exp_add,← log_abs,
    exp_log (abs_pos.mpr (node_ne hy)),← sq,sq_abs]

theorem finite_grid_exp {h w : ℝ} (N k : ℕ) (ho : OffGrid h w) :
    finiteGrid N k h w = exp (-(2*((N:ℝ)*kernel w + retained h w k))) := by
  have hw : w ≠ 0 := by simpa using ho 0
  have hn (j : ℕ) : w - ((j:ℝ)+1)*h ≠ 0 :=
    sub_ne_zero.mpr (by simpa using ho ((j:ℤ)+1))
  simp only [finiteGrid,node_exp hw,node_exp (hn _),← exp_nat_mul,← exp_sum,
    ← exp_add,exp_eq_exp,retained]
  rw [sum_neg_distrib,← Finset.mul_sum]
  ring

end PriceOfLocality.U1
