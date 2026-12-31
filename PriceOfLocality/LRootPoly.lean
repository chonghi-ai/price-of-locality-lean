import PriceOfLocality.LRootBase

/-! Real and complex root factors, including the positivity part of (5.2). -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial ComplexConjugate Set

/-- Complex polynomial with one normalized linear factor per multiset entry. -/
def rootPoly (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun w => 1 - X * C w⁻¹).prod

theorem rootPoly_eval (s : Multiset ℂ) (z : ℂ) : (rootPoly s).eval z = factors s z := by
  simp [rootPoly, eval_multiset_prod, factors, -Polynomial.X_mul_C, div_eq_mul_inv]

theorem rootPoly_zero (s : Multiset ℂ) : (rootPoly s).eval 0 = 1 := by
  rw [rootPoly_eval, factors_zero]

theorem rootPoly_ne (s : Multiset ℂ) : rootPoly s ≠ 0 := by
  intro he
  have h := rootPoly_zero s
  simp [he] at h

theorem rootPoly_degree {s : Multiset ℂ} (hs : ∀ w ∈ s, w ≠ 0) :
    (rootPoly s).natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [rootPoly]
  | cons w s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    have hC : (1 - X * C w⁻¹ : ℂ[X]) = C (-w⁻¹) * (X - C w) := by
      rw [map_neg, mul_sub, neg_mul, neg_mul, ← C_mul, inv_mul_cancel₀ hs.1, map_one]
      ring
    have hL : (1 - X * C w⁻¹ : ℂ[X]).natDegree = 1 := by
      rw [hC, natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero hs.1)), natDegree_X_sub_C]
    have hn : (1 - X * C w⁻¹ : ℂ[X]) ≠ 0 := by
      intro he
      rw [he, natDegree_zero] at hL
      exact zero_ne_one hL
    rw [rootPoly, Multiset.map_cons, Multiset.prod_cons]
    change ((1 - X * C w⁻¹) * rootPoly s).natDegree = _
    rw [natDegree_mul hn (rootPoly_ne _), hL, ih hs.2, Multiset.card_cons, add_comm]

theorem rootPoly_conj (s : Multiset ℂ) :
    (rootPoly s).map (conj : ℂ →+* ℂ) = rootPoly (s.map conj) := by
  simp [rootPoly, Polynomial.map_multiset_prod]

def realFactors (s : Multiset ℂ) : ℝ[X] :=
  ∑ i ∈ (rootPoly s).support, C ((rootPoly s).coeff i).re * X ^ i

theorem realFactors_map {s : Multiset ℂ} (hs : s.map conj = s) :
    (realFactors s).map (algebraMap ℝ ℂ) = rootPoly s := by
  have hc (i : ℕ) : ↑((rootPoly s).coeff i).re = (rootPoly s).coeff i := by
    apply Complex.conj_eq_iff_re.mp
    rw [← Polynomial.coeff_map, rootPoly_conj, hs]
  unfold realFactors
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ (rootPoly s).as_sum_support_C_mul_X_pow.symm
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  exact congrArg (fun z : ℂ => C z * X ^ i) (hc i)

def nearPoly (B : ℝ[X]) (R : ℝ) : ℝ[X] := realFactors (near (rootsC B) R)
def farPoly (B : ℝ[X]) (R : ℝ) : ℝ[X] := C (B.eval 0) * realFactors (far (rootsC B) R)

theorem nearPoly_eval (B : ℝ[X]) (R : ℝ) (z : ℂ) :
    ((nearPoly B R).map (algebraMap ℝ ℂ)).eval z = factors (near (rootsC B) R) z := by
  rw [nearPoly, realFactors_map (near_conj (rootsC_conj B) R), rootPoly_eval]

theorem farPoly_eval (B : ℝ[X]) (R : ℝ) (z : ℂ) :
    ((farPoly B R).map (algebraMap ℝ ℂ)).eval z =
    ↑(B.eval (0:ℝ)) * factors (far (rootsC B) R) z := by
  rw [farPoly, Polynomial.map_mul, Polynomial.map_C,
      realFactors_map (far_conj (rootsC_conj B) R), eval_mul, eval_C, rootPoly_eval]
  rfl

theorem root_decomposition {B : ℝ[X]} (h : 0 < B.eval 0) (R : ℝ) :
    B = nearPoly B R * farPoly B R := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  apply Polynomial.funext
  intro z
  rw [rootsC_eval h, Polynomial.map_mul, eval_mul, nearPoly_eval, farPoly_eval]
  rw [mul_left_comm (factors _ _), ← factors_add _ _ z, near_add_far]


theorem nearPoly_zero (B : ℝ[X]) (R : ℝ) : (nearPoly B R).eval 0 = 1 := by
  apply Complex.ofReal_injective
  rw [← rootsC_eval_real, nearPoly_eval, Complex.ofReal_zero, factors_zero, Complex.ofReal_one]

theorem farPoly_zero (B : ℝ[X]) (R : ℝ) : (farPoly B R).eval 0 = B.eval 0 := by
  apply Complex.ofReal_injective
  rw [← rootsC_eval_real, farPoly_eval, Complex.ofReal_zero, factors_zero, mul_one]

theorem farPoly_positive {B : ℝ[X]} (h : 0 < B.eval 0) {R t : ℝ} (ht : |t| < R) :
    0 < (farPoly B R).eval t := by
  have hR := (abs_nonneg _).trans_lt ht
  by_contra! he
  obtain ⟨x,hx,hx0⟩ := isPreconnected_Ioo.intermediate_value
    (show t ∈ Ioo (-R) R from abs_lt.mp ht)
    (show (0 : ℝ) ∈ Ioo (-R) R from ⟨neg_lt_zero.mpr hR, hR⟩)
    (farPoly B R).continuous.continuousOn
    (show (0 : ℝ) ∈ Icc ((farPoly B R).eval t) ((farPoly B R).eval 0)
      from ⟨he, (farPoly_zero B R).symm ▸ h.le⟩)
  have ho : (x : ℂ) ∉ far (rootsC B) R := by
    intro hm
    have hle := (Multiset.mem_filter.mp hm).2
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    exact (abs_lt.mpr hx).not_ge hle
  have hu : ∀ z ∈ far (rootsC B) R, z ≠ 0 :=
    fun z hz => rootsC_ne h z (Multiset.mem_filter.mp hz).1
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (factors_ne_zero hu ho)
  rw [← farPoly_eval B R, rootsC_eval_real] at hn
  exact hn (Complex.ofReal_eq_zero.mpr hx0)

end PriceOfLocality.Lower
