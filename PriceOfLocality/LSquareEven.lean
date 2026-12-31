import PriceOfLocality.LRootPoly

/-! Interior real multiplicities in (5.14).
An odd multiplicity makes the polynomial negative on one side of the root. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Set Filter Topology

theorem realRoot_even {B : ℝ[X]} (hB : B ≠ 0)
    (h : ∀ x ∈ band, 0 ≤ B.eval x) {a : ℝ} (ha : |a| < 1) :
    Even (B.rootMultiplicity a) := by
  by_contra hc
  have hodd := Nat.not_even_iff_odd.mp hc
  obtain ⟨q, hq, hd⟩ := B.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hB a
  have hn : q.eval a ≠ 0 := fun e => hd (dvd_iff_isRoot.mpr e)
  have hp : ∀ᶠ x in 𝓝 a, 0 ≤ (x-a)^(B.rootMultiplicity a) * q.eval x := by
    filter_upwards [Icc_mem_nhds (abs_lt.mp ha).1 (abs_lt.mp ha).2] with x hx
    have hx' := h x hx
    rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hx'
    exact hx'
  have hcont : Tendsto (fun x => q.eval x) (𝓝 a) (𝓝 (q.eval a)) :=
    q.continuous.continuousAt
  rcases hn.lt_or_gt with hn | hn
  · have hv : ∀ᶠ x in 𝓝[>] a, False := by
      filter_upwards [hp.filter_mono nhdsWithin_le_nhds,
        (hcont.eventually_lt_const hn).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x hx hn' hx'
      exact hx.not_gt (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hx') _) hn')
    exact hv.exists.choose_spec
  · have hv : ∀ᶠ x in 𝓝[<] a, False := by
      filter_upwards [hp.filter_mono nhdsWithin_le_nhds,
        (hcont.eventually_const_lt hn).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x hx hn' hx'
      exact hx.not_gt (mul_neg_of_neg_of_pos (hodd.pow_neg (sub_neg.mpr hx')) hn')
    exact hv.exists.choose_spec

theorem near_count_real_even {B : ℝ[X]} (hB : 0 < B.eval 0)
    (h : ∀ x ∈ band, 0 ≤ B.eval x) {R : ℝ} (hR : R ≤ 1) (a : ℝ) :
    Even ((near (rootsC B) R).count (a : ℂ)) := by
  rw [near, Multiset.count_filter]
  split_ifs with hlt
  · rw [Complex.norm_real, Real.norm_eq_abs] at hlt
    have hb : B ≠ 0 := by
      intro e
      simp [e] at hB
    have he := realRoot_even hb h (hlt.trans_le hR)
    rw [eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective a] at he
    rw [rootsC, count_roots]
    exact he
  · exact Even.zero

end PriceOfLocality.Lower
