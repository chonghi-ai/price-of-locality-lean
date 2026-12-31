import PriceOfLocality.D6LRoot

/-! Markov–Lukács on [-1,1], with parity fixed by the degree budget.
A remaining constant can absorb any unused budget using affine factors 1. -/
noncomputable section
namespace PriceOfLocality.Dim
open Polynomial Real

theorem factor_shape {p : ℝ[X]} (hd : 0 < p.natDegree)
    (h : ∀ x ∈ band, 0 ≤ p.eval x) :
    (∃ f : ℝ[X], f.natDegree = 1 ∧ f ∣ p ∧ (∀ x ∈ band, 0 ≤ f.eval x) ∧
      ∃ a, ∀ x ∈ band, x ≠ a → 0 < f.eval x) ∨ ∃ x y, conjQuad x y ∣ p := by
  have hp : p ≠ 0 := by intro e; simp [e] at hd
  obtain ⟨z,hz⟩ := Complex.exists_root (f := p.map Complex.ofRealHom)
    (natDegree_pos_iff_degree_pos.mp (by
      rw [natDegree_map_eq_of_injective Complex.ofRealHom.injective]; exact hd))
  change (p.map Complex.ofRealHom).eval z = 0 at hz
  rw [eval_map] at hz
  by_cases hi : z.im = 0
  · let a := z.re
    have he : Complex.ofRealHom a = z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)
    have hr : p.IsRoot a := by
      change p.eval a = 0
      apply Complex.ofRealHom.injective
      rw [map_zero, ← eval₂_at_apply, he, hz]
    by_cases ha : |a| < 1
    · have heven := Lower.realRoot_even hp h ha
      have hpos := (rootMultiplicity_pos hp).mpr hr
      obtain ⟨k,hk⟩ := heven
      refine Or.inr ⟨a,0,?_⟩
      simp only [conjQuad, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        map_zero, add_zero]
      exact (pow_dvd_pow _ (show 2 ≤ p.rootMultiplicity a by omega)).trans
        (p.pow_rootMultiplicity_dvd a)
    · have hv := dvd_iff_isRoot.mpr hr
      rcases not_and_or.mp (mt abs_lt.mpr ha) with hl | hu
      · refine Or.inl ⟨X-C a, natDegree_X_sub_C _, hv, ?_, a, ?_⟩
        · intro x hx
          simpa using sub_nonneg.mpr ((le_of_not_gt hl).trans hx.1)
        · intro x hx hxa
          simpa using sub_pos.mpr (lt_of_le_of_ne ((le_of_not_gt hl).trans hx.1) hxa.symm)
      · refine Or.inl ⟨-(X-C a), by rw [natDegree_neg, natDegree_X_sub_C], neg_dvd.mpr hv,
          ?_, a, ?_⟩
        · intro x hx
          simp only [eval_neg, eval_sub, eval_X, eval_C]
          exact neg_nonneg.mpr (sub_nonpos.mpr (hx.2.trans (le_of_not_gt hu)))
        · intro x hx hxa
          simp only [eval_neg, eval_sub, eval_X, eval_C]
          exact neg_pos.mpr (sub_neg.mpr (lt_of_le_of_ne (hx.2.trans (le_of_not_gt hu)) hxa))
  · exact Or.inr ⟨_,_,conjQuad_dvd hi hz⟩

theorem lukacs {m : ℕ} {p : ℝ[X]} (hd : p.natDegree ≤ m)
    (h : ∀ x ∈ band, 0 ≤ p.eval x) : Luk m p := by
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
      have hx : 0 ≤ x := by simpa using h 0 (by norm_num [band])
      change LukEven 0 (C x)
      exact ⟨C (√x), 0, by simp, Or.inl rfl, fun t => by simp [sq_sqrt hx]⟩
    by_cases hlin : p.natDegree ≤ 1
    · have ho : Luk (m-1) 1 := ih (m-1) (by omega) (by simp) (fun _ _ => by simp)
      have hr := luk_linear hlin h ho
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m), mul_one] at hr
    have hp : p ≠ 0 := by intro e; simp [e] at hlin
    rcases factor_shape (by omega : 0 < p.natDegree) h with
      ⟨f,hf,⟨g,rfl⟩,hf0,a,ha⟩ | ⟨x,y,g,rfl⟩
    · rw [natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp), hf] at hd
      have hg := ih (m-1) (by omega) (show g.natDegree ≤ m-1 by omega)
        (quotient_nonneg ha h)
      have he := luk_linear hf.le hf0 hg
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at he
    · rw [natDegree_mul (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp), deg_quad] at hd
      have ha : ∀ t ∈ band, t ≠ x → 0 < (conjQuad x y).eval t := by
        intro t _ ht
        rw [eval_conjQuad]
        exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)) (sq_nonneg _)
      have hg := ih (m-2) (by omega) (show g.natDegree ≤ m-2 by omega)
        (quotient_nonneg ha h)
      have he := luk_quad x y hg
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ m)] at he

end PriceOfLocality.Dim
