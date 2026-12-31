import PriceOfLocality.D1Reflection

/-! The affine changes of variable of Proposition 7.1. -/
noncomputable section
namespace PriceOfLocality
open Polynomial Set

/-- Moving from (β,c) to (β',c') by evaluating the old rates at p(t). -/
def FillMap (β c β' c' : ℝ) (p : Polynomial ℝ) : Prop :=
  p.natDegree ≤ 1 ∧ (∀ t ∈ band, p.eval t ∈ band) ∧
    ∀ t, fillTarget β c (p.eval t) = fillTarget β' c' t

def affineRate (a p : Polynomial ℝ) (x : ℝ) : ℝ := a.eval (p.eval (Real.cos x))

variable {m : ℕ} {δ β c β' c' r : ℝ} {a b p : Polynomial ℝ}

theorem affineRate_trig (ha : a.natDegree ≤ m) (hp : p.natDegree ≤ 1) :
    Trig m (affineRate a p) := by
  have hd : (a.comp p).natDegree ≤ m :=
    natDegree_comp_le.trans ((Nat.mul_le_mul ha hp).trans (Nat.mul_one m).le)
  simpa only [affineRate, eval_comp] using trig_of_poly hd

/-- Apply the affine map to both reflected polynomials without imposing
any relation between them. The original positive floor is retained. -/
theorem FillMap.lift (hp : FillMap β c β' c' p) (ha : a.natDegree ≤ m)
    (hb : b.natDegree ≤ m) (hr : 0 < r)
    (hs : ∀ t ∈ band, slice δ r (fillTarget β c t) (a.eval t) (b.eval t)) :
    FillFeasible m δ β' c' (affineRate a p) (affineRate b p) ∧
    r ≤ circGap (affineRate a p) (affineRate b p) := by
  have hx (x : ℝ) : slice δ r (fillTarget β' c' (Real.cos x))
      (affineRate a p x) (affineRate b p x) := by
    rw [← hp.2.2]
    exact hs _ (hp.2.1 _ (Real.cos_mem_Icc x))
  have hpos (x : ℝ) := hr.trans_le (hx x).2.2.1
  have hf : FillFeasible m δ β' c' (affineRate a p) (affineRate b p) :=
    ⟨affineRate_trig ha hp.1, affineRate_trig hb hp.1,
      fun x => (hx x).1, fun x => (hx x).2.1, hpos,
      fun x => (residual_iff (hpos x)).1 (hx x).2.2.2.2⟩
  refine ⟨hf, ?_⟩
  obtain ⟨x,ex⟩ := hf.extrema.1.1
  obtain ⟨y,ey⟩ := hf.extrema.2.1
  have hl : r ≤ circMin (affineRate a p) (affineRate b p) := ex ▸ (hx x).2.2.1
  have hu : circMax (affineRate a p) (affineRate b p) ≤ 1 := ey ▸ (hx y).2.2.2.1
  exact (le_div_iff₀ hf.pos_bounds.2.2).2 ((mul_le_of_le_one_right hr.le hu).trans hl)

theorem FillMap.transfer (hp : FillMap β c β' c' p) {u v : ℝ → ℝ}
    (h : FillFeasible m δ β c u v) :
    ∃ u' v', FillFeasible m δ β' c' u' v' ∧ circGap u v ≤ circGap u' v' := by
  obtain ⟨a,b,ha,hb,_,_,hs⟩ := h.reflect
  exact ⟨_,_,hp.lift ha hb h.gap_mem.1 hs⟩

/-- Taking suprema uses the inserted zero, including when the source is empty. -/
theorem FillMap.value_le (hp : FillMap β c β' c' p) (m : ℕ) (δ : ℝ) :
    fillValue m δ β c ≤ fillValue m δ β' c' := by
  have hu := fillValue_lub m δ β' c'
  apply (fillValue_lub m δ β c).2
  rintro r (rfl | ⟨u,v,h,rfl⟩)
  · exact hu.1 (mem_insert _ _)
  obtain ⟨u',v',hf,hg⟩ := hp.transfer h
  exact hg.trans (hu.1 (mem_insert_of_mem _ ⟨u',v',hf,rfl⟩))

def shiftFromHalf (c : ℝ) : Polynomial ℝ := C (1 + |c|)⁻¹ * (X - C c)
def shiftToHalf (c : ℝ) : Polynomial ℝ := C c + C (1 - |c|) * X

theorem shiftFromHalf_eval (c t : ℝ) :
    (shiftFromHalf c).eval t = (t - c) / (1 + |c|) := by
  rw [shiftFromHalf, eval_mul, eval_sub, eval_C, eval_C, eval_X, div_eq_inv_mul]

theorem shiftToHalf_eval (c t : ℝ) :
    (shiftToHalf c).eval t = c + (1 - |c|) * t := by
  rw [shiftToHalf, eval_add, eval_mul, eval_C, eval_C, eval_X]

theorem shiftFromHalf_map (β c : ℝ) :
    FillMap (β * (1 + |c|)) 0 β c (shiftFromHalf c) := by
  have h : 0 < 1 + |c| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg c)
  refine ⟨(natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp)), ?_, ?_⟩
  · intro t ht
    rw [shiftFromHalf_eval]
    apply abs_le.mp
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact (abs_sub t c).trans (add_le_add_left (abs_le.mpr ht) _)
  · intro t
    rw [shiftFromHalf_eval, fillTarget, fillTarget, sub_zero]
    have he : 2 * (β * (1 + |c|)) * ((t - c) / (1 + |c|)) = 2 * β * (t - c) := by
      field_simp
    rw [he]

theorem shiftToHalf_map (β : ℝ) (hc : |c| < 1) :
    FillMap β c (β * (1 - |c|)) 0 (shiftToHalf c) := by
  have h := sub_pos.mpr hc
  refine ⟨(natDegree_add_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans (by simp))), ?_, ?_⟩
  · intro t ht
    rw [shiftToHalf_eval]
    apply abs_le.mp
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos h]
    linarith only [mul_le_of_le_one_right h.le (abs_le.mpr ht)]
  · intro t
    rw [shiftToHalf_eval, fillTarget, fillTarget, sub_zero,
      show 2 * β * (c + (1 - |c|)*t - c) = 2 * (β * (1 - |c|)) * t by ring]

end PriceOfLocality
