import PriceOfLocality.U2Scalar

/-! Equation (6.4). The multiset representation counts repeated zeros. -/
noncomputable section
namespace PriceOfLocality.U2

open Real

def recipSum (s : Multiset ℝ) : ℝ := (s.map fun z => z⁻¹).sum

def cubicSum (s : Multiset ℝ) : ℝ := (s.map fun z => (z⁻¹)^3).sum

def edgeProduct (s : Multiset ℝ) (x : ℝ) : ℝ :=
  (s.map fun z => ((z-x)/(z+x))^2).prod

def ell (s : Multiset ℝ) (x : ℝ) : ℝ := -log (edgeProduct s x)

theorem term_cubic {Z z : ℝ} (hZ : 0 < Z) (hz : Z ≤ z) :
    (z⁻¹)^3 ≤ z⁻¹ / Z^2 := by
  have hp := hZ.trans_le hz
  calc
    (z⁻¹)^3 = z⁻¹ / z^2 := by rw [div_eq_mul_inv,← inv_pow]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hZ.le hz _)

theorem edge_sum {s : Multiset ℝ} {Z x : ℝ} (hx : 0 ≤ x) (hxZ : x < Z)
    (hs : ∀ z ∈ s, Z ≤ z) :
    0 < edgeProduct s x ∧
    0 ≤ ell s x - 4*x*recipSum s ∧
    ell s x - 4*x*recipSum s ≤ ((4/3)*x^3/(1-x^2/Z^2))*cubicSum s ∧
    cubicSum s ≤ recipSum s / Z^2 := by
  induction s using Multiset.induction_on with
  | empty => simp [edgeProduct,ell,recipSum,cubicSum]
  | cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self z s)
    have hZ := hx.trans_lt hxZ
    have hz' := hZ.trans_le hz
    have hratio : 0 < ((z-x)/(z+x))^2 :=
      pow_pos (div_pos (sub_pos.mpr (hxZ.trans_le hz)) (add_pos_of_pos_of_nonneg hz' hx)) _
    obtain ⟨hp,hlo,hhi,hc⟩ := ih (fun t ht => hs t (Multiset.mem_cons_of_mem ht))
    obtain ⟨ha,hb⟩ := edge_single hx hxZ hz
    have he : edgeProduct (z ::ₘ s) x = ((z-x)/(z+x))^2 * edgeProduct s x := by
      simp only [edgeProduct,Multiset.map_cons,Multiset.prod_cons]
    have hlog : ell (z ::ₘ s) x = -log (((z-x)/(z+x))^2) + ell s x := by
      rw [ell,he,log_mul hratio.ne' hp.ne',ell,neg_add]
    have hrec : recipSum (z ::ₘ s) = z⁻¹ + recipSum s := by
      simp only [recipSum,Multiset.map_cons,Multiset.sum_cons]
    have hcub : cubicSum (z ::ₘ s) = (z⁻¹)^3 + cubicSum s := by
      simp only [cubicSum,Multiset.map_cons,Multiset.sum_cons]
    rw [he,hlog,hrec,hcub]
    refine ⟨mul_pos hratio hp,?_,?_,?_⟩
    · linarith only [ha,hlo]
    · linarith only [hb,hhi]
    · rw [add_div]
      exact add_le_add (term_cubic hZ hz) hc

/-- The first conclusion of Lemma 6.3, with the exact coefficient 4/3. -/
theorem edge_bounds {s : Multiset ℝ} {Z x : ℝ}
    (hs : ∀ z ∈ s, Z ≤ z) (hn : recipSum s = 1/2) (hx : 0 ≤ x) (hxZ : x < Z) :
    0 ≤ ell s x - 2*x ∧
    ell s x - 2*x ≤ (4/3)*(x^3*cubicSum s)/(1-x^2/Z^2) ∧
    cubicSum s ≤ 1/(2*Z^2) := by
  obtain ⟨_,hl,hu,hc⟩ := edge_sum hx hxZ hs
  rw [hn,show 4*x*(1/2) = 2*x by ring] at hl hu
  rw [hn,div_div] at hc
  exact ⟨hl,hu.trans_eq (by ring),hc⟩

end PriceOfLocality.U2
