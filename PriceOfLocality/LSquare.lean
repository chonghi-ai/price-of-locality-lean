import PriceOfLocality.LSquareEven

/-! Conjugate-pair selection and normalized square-root factorization (5.14). -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial ComplexConjugate

/-- Take all upper half-plane roots, half of the real multiplicities, and no others. -/
def halfCount (s : Multiset ℂ) (z : ℂ) : ℕ :=
  if 0 < z.im then s.count z else if z.im = 0 then s.count z / 2 else 0

def halfRoots (s : Multiset ℂ) : Multiset ℂ :=
  s.toFinset.val.bind fun z => Multiset.replicate (halfCount s z) z

theorem halfRoots_count (s : Multiset ℂ) (z : ℂ) :
    (halfRoots s).count z = halfCount s z := by
  rw [halfRoots, Multiset.count_bind]
  simp only [Multiset.count_replicate]
  change (∑ w ∈ s.toFinset, if w = z then halfCount s w else 0) = halfCount s z
  simp only [Finset.sum_ite_eq', Multiset.mem_toFinset]
  split_ifs with hz
  · rfl
  · simp [halfCount, Multiset.count_eq_zero.mpr hz]

theorem halfRoots_conj_add {s : Multiset ℂ} (h : s.map conj = s)
    (hreal : ∀ a : ℝ, Even (s.count (a : ℂ))) :
    s = halfRoots s + (halfRoots s).map conj := by
  apply Multiset.ext.mpr
  intro z
  have hz := Multiset.count_map_eq_count' (conj : ℂ →+* ℂ) s
    (conj : ℂ →+* ℂ).injective z
  rw [h] at hz
  have hc := Multiset.count_map_eq_count' (conj : ℂ →+* ℂ) (halfRoots s)
    (conj : ℂ →+* ℂ).injective (conj z)
  rw [starRingEnd_self_apply] at hc
  rw [Multiset.count_add, hc, halfRoots_count, halfRoots_count]
  rcases lt_trichotomy z.im 0 with hn | he | hp
  · simp [halfCount, hz, hn, hn.not_gt, hn.ne]
  · obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.mp (Complex.conj_eq_iff_im.mpr he)
    have hhalf := Nat.two_mul_div_two_of_even (ha.symm ▸ hreal a : Even (s.count z))
    simpa [halfCount, he, hz, two_mul] using hhalf.symm
  · simp [halfCount, hp, hp.not_gt, hp.ne']

theorem factors_conj (s : Multiset ℂ) (t : ℝ) :
    factors (s.map conj) t = conj (factors s t) := by
  simp [factors, map_multiset_prod]

theorem near_square {B : ℝ[X]} (h0 : 0 < B.eval 0)
    (h : ∀ x ∈ band, 0 ≤ B.eval x) {R : ℝ} (hR : R ≤ 1) :
    ∃ H : Multiset ℂ, near (rootsC B) R = H + H.map conj ∧
      (∀ z ∈ H, z ≠ 0) ∧
      count (rootsC B) R = 2 * H.card ∧
      (rootPoly H).eval 0 = 1 ∧ (rootPoly H).natDegree = H.card ∧
      ∀ t : ℝ, (nearPoly B R).eval t = ‖factors H t‖ ^ 2 ∧
        (nearPoly B R).eval t = ‖(rootPoly H).eval (t : ℂ)‖ ^ 2 := by
  let H := halfRoots (near (rootsC B) R)
  have hsum : near (rootsC B) R = H + H.map conj :=
    halfRoots_conj_add (near_conj (rootsC_conj B) R) (near_count_real_even h0 h hR)
  have hn : ∀ z ∈ H, z ≠ 0 := by
    intro z hz
    have hm : z ∈ near (rootsC B) R := hsum.symm ▸ Multiset.mem_add.mpr (Or.inl hz)
    exact rootsC_ne h0 z (Multiset.mem_filter.mp hm).1
  refine ⟨H, hsum, hn, ?_, rootPoly_zero _, rootPoly_degree hn, ?_⟩
  · rw [count, hsum, Multiset.card_add, Multiset.card_map, two_mul]
  · intro t
    rw [rootPoly_eval]
    suffices he : (nearPoly B R).eval t = ‖factors H t‖ ^ 2 from ⟨he,he⟩
    apply Complex.ofReal_injective
    rw [← rootsC_eval_real, nearPoly_eval, hsum, factors_add, factors_conj,
      Complex.mul_conj, Complex.sq_norm]

end PriceOfLocality.Lower
