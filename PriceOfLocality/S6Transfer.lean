import PriceOfLocality.S6Fold

/-! One simultaneous Landen step. All roots are counted with multiplicity
and projected to positive real numbers after both transformations. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set Lower Polynomial

theorem transfer_ratio {x u c : ℝ} {H : Multiset ℝ}
    (hp : 0 < (folded u H).eval (-x))
    (hb : 0 < 1-c*((folded u H).eval x / (folded u H).eval (-x))^2) :
    0 < (transfer u c H).eval (-x) ∧
    (transfer u c H).eval x / (transfer u c H).eval (-x) =
      (((folded u H).eval x / (folded u H).eval (-x))^2-c) /
       (1-c*((folded u H).eval x / (folded u H).eval (-x))^2) := by
  rw [transfer_eval,transfer_eval,neg_neg]
  generalize (folded u H).eval (-x) = a at *
  generalize (folded u H).eval x = b at *
  have h1 : a^2-c*b^2 = a^2*(1-c*(b/a)^2) := by field_simp
  have h2 : b^2-c*a^2 = a^2*((b/a)^2-c) := by field_simp
  rw [h1,h2,mul_div_mul_left _ _ (by positivity : a^2 ≠ 0)]
  exact ⟨by positivity,rfl⟩

theorem project_roots {x : ℝ} {B : ℝ[X]} (hx : 0 < x) (h0 : 0 < B.eval 0)
    (hb : 0 < B.eval (-x)) :
    realRatio ((rootsC B).map norm) x ≤ (B.eval x / B.eval (-x))^2 := by
  have he (t : ℝ) : |B.eval t| = B.eval 0 * ‖factors (rootsC B) t‖ := by
    have h := congrArg norm (rootsC_eval h0 (t:ℂ))
    rwa [rootsC_eval_real,Complex.norm_real,Real.norm_eq_abs,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] at h
  have hd : factors (rootsC B) (-(x:ℂ)) ≠ 0 := by
    intro h
    have hh := he (-x)
    rw [Complex.ofReal_neg,h,norm_zero,mul_zero,abs_of_pos hb] at hh
    exact hb.ne' hh
  apply (realRootReplacement hx (rootsC_ne h0) hd).trans
  rw [← mul_div_mul_left _ _ h0.ne', ← Complex.ofReal_neg,← he,← he,← abs_div,sq_abs]

theorem simultaneous_step {r v : ℝ} {H : Multiset ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hH : ∀ z ∈ H, 0 < z) (he : ∀ t ∈ Icc r 1, realRatio H t ≤ v) :
    ∃ H' : Multiset ℝ, (∀ z ∈ H', 0 < z) ∧ 1 ≤ H'.card ∧ H'.card ≤ 4*H.card ∧
      ∀ x ∈ Icc (descend r) 1, realRatio H' x ≤ descend v := by
  have hd := descend_mem hr
  have hdv := descend_mem hv
  let c := √(descend v)
  have hc : c < 1 := (sqrt_lt' one_pos).mpr (by simpa using hdv.2)
  let B := transfer (descend r) c H
  have h0 : 0 < B.eval 0 := transfer_zero hd.1 hc H
  let H' := (rootsC B).map norm
  have interval : ∀ x ∈ Icc (descend r) 1, realRatio H' x ≤ descend v := by
    intro x hx
    have hx' := hd.1.trans_le hx.1
    obtain ⟨hp,hy⟩ := folded_ratio hd.1 hx' hH
    have hv' := (hy.le.trans (he _ (fold_mem hr hx)))
    obtain ⟨hb,hv''⟩ := fold_value hv ⟨sq_nonneg _,hv'⟩
    obtain ⟨hb',ht⟩ := transfer_ratio hp hb
    apply (project_roots hx' h0 hb').trans
    rwa [ht]
  refine ⟨H',?_,?_,?_,interval⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
    exact norm_pos_iff.mpr (rootsC_ne h0 w hw)
  · by_contra! h
    have hh := Multiset.card_eq_zero.mp (by omega : H'.card = 0)
    have h1 := interval 1 (right_mem_Icc.mpr hd.2.le)
    simp only [hh,realRatio,Multiset.map_zero,Multiset.prod_zero] at h1
    exact hdv.2.not_ge h1
  · rw [show H' = (rootsC B).map norm from rfl,Multiset.card_map,rootsC]
    exact (card_roots' _).trans (natDegree_map_le.trans (transfer_degree _ _ _))

end PriceOfLocality.Ell
