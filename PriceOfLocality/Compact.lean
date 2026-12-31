import PriceOfLocality.Batch02
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Theorem 4.3, compactness and attainment for (4.4)

Use the coefficient space and the pointwise topology on the full band.
The evaluation map is a closed embedding. Pulling back a product of compact
intervals bounds the coefficients in a compact set. The original LP has
closed constraints in these coordinates, including at zero denominators.
-/

noncomputable section
namespace PriceOfLocality
open Set Polynomial

/-- The first m+1 coefficients, interpreted as a polynomial. -/
def coeffPoly (m : ℕ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ[X] :=
  (degreeLT ℝ (m + 1)).subtype.comp (degreeLTEquiv ℝ (m + 1)).symm.toLinearMap

theorem coeffPoly_degree (m : ℕ) (a : Fin (m + 1) → ℝ) :
    (coeffPoly m a).natDegree ≤ m := by
  rw [natDegree_le_iff_degree_le, ← mem_degreeLE, ← degreeLT_succ_eq_degreeLE]
  exact ((degreeLTEquiv ℝ (m + 1)).symm a).property

theorem exists_coeffPoly {m : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ m) :
    ∃ a, coeffPoly m a = p := by
  rw [natDegree_le_iff_degree_le, ← mem_degreeLE, ← degreeLT_succ_eq_degreeLE] at hp
  refine ⟨degreeLTEquiv ℝ (m + 1) ⟨p, hp⟩, ?_⟩
  exact congrArg Subtype.val ((degreeLTEquiv ℝ (m + 1)).symm_apply_apply ⟨p, hp⟩)

def coeffAt (m : ℕ) (t : ℝ) : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun a := (coeffPoly m a).eval t
  map_add' a b := by rw [map_add, eval_add]
  map_smul' r a := by rw [map_smul, eval_smul]; rfl

/-- Evaluation at every point of the band is a closed embedding of the
finite coefficient space, using uniqueness of polynomials on an infinite set. -/
theorem coeffBand_closedEmbedding (m : ℕ) :
    Topology.IsClosedEmbedding (fun a (t : band) => (coeffPoly m a).eval t.val) := by
  let E : (Fin (m + 1) → ℝ) →ₗ[ℝ] (band → ℝ) :=
    LinearMap.pi fun t : band => coeffAt m t
  change Topology.IsClosedEmbedding E
  apply LinearMap.isClosedEmbedding_of_injective
  apply LinearMap.ker_eq_bot.mpr
  intro a b hab
  apply (degreeLTEquiv ℝ (m + 1)).symm.injective
  apply Subtype.ext
  apply Polynomial.eq_of_infinite_eval_eq
  apply (show band.Infinite from Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono
  exact fun t ht => congrFun hab ⟨t, ht⟩

theorem coeffBand_compact (m : ℕ) :
    IsCompact {a | ∀ t : band, (coeffPoly m a).eval t.val ∈ Icc (-1) 1} := by
  have hk : IsCompact {f : band → ℝ | ∀ t, f t ∈ Icc (-1) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  exact (coeffBand_closedEmbedding m).isCompact_preimage hk

/-- Finite coordinates of a feasible triple in the order q, o, r. -/
def lpRegion (m : ℕ) (δ β : ℝ) :
    Set ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × ℝ) :=
  {x | LPFeasible m δ β (coeffPoly m x.1) (coeffPoly m x.2.1) x.2.2}

theorem lpRegion_closed (m : ℕ) (δ β : ℝ) : IsClosed (lpRegion m δ β) := by
  let D := (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × ℝ
  let Q : ℝ → D → ℝ := fun t x => (coeffPoly m x.1).eval t
  let O : ℝ → D → ℝ := fun t x => (coeffPoly m x.2.1).eval t
  let r : D → ℝ := fun x => x.2.2
  have hQ (t : ℝ) : Continuous (Q t) :=
    (coeffAt m t).continuous_of_finiteDimensional.comp continuous_fst
  have hO (t : ℝ) : Continuous (O t) :=
    (coeffAt m t).continuous_of_finiteDimensional.comp continuous_snd.fst
  have hr : Continuous r := continuous_snd.snd
  have he : lpRegion m δ β =
      {x : D | (∀ t, Q (-t) x = Q t x) ∧
               (∀ t, O (-t) x = -O t x) ∧
               (∀ t ∈ band, |O t x| ≤ Q t x / 2) ∧
               0 ≤ r x ∧ (∀ t ∈ band, r x ≤ Q t x) ∧
               (∀ t ∈ band, Q t x ≤ 1) ∧
               (∀ t ∈ band, |O t x - target β t * Q t x| ≤ δ * Q t x)} := by
    ext x
    constructor
    · intro h
      change LPFeasible _ _ _ _ _ _ at h
      exact ⟨h.evenQ, h.oddO, h.amplitude, h.nonneg, h.lower, h.upper, h.residual⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
      exact ⟨⟨coeffPoly_degree _ _, coeffPoly_degree _ _, h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇⟩
  rw [he]
  simp only [setOf_and, setOf_forall]
  refine IsClosed.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · exact isClosed_iInter fun t => isClosed_eq (hQ (-t)) (hQ t)
  · exact isClosed_iInter fun t => isClosed_eq (hO (-t)) (hO t).neg
  · exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le (hO t).abs ((hQ t).div_const 2)
  · exact isClosed_le continuous_const hr
  · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le hr (hQ t)
  · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le (hQ t) continuous_const
  · exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_le ((hO t).sub (continuous_const.mul (hQ t))).abs (continuous_const.mul (hQ t))

/-- The q and o coordinates are bounded via the pointwise interval constraints.
No positive floor is required for compactness. -/
theorem lpRegion_compact (m : ℕ) (δ β : ℝ) : IsCompact (lpRegion m δ β) := by
  have hc := coeffBand_compact m
  have hr : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  apply (hc.prod (hc.prod hr)).of_isClosed_subset (lpRegion_closed m δ β)
  intro x hf
  change LPFeasible m δ β (coeffPoly m x.1) (coeffPoly m x.2.1) x.2.2 at hf
  refine ⟨?_, ?_, lpValues_mem ⟨_, _, hf⟩⟩
  · intro t
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (hf.nonneg.trans (hf.lower t.val t.property)),
      hf.upper t.val t.property⟩
  · intro t
    apply abs_le.mp
    exact (hf.amplitude t.val t.property).trans (by linarith [hf.upper t.val t.property])

/-- The LP values in the original definitions are precisely the projection of
the finite-coordinate feasible region onto the floor coordinate. -/
theorem lpValues_eq_projection (m : ℕ) (δ β : ℝ) :
    lpValues m δ β = (fun x => x.2.2) '' lpRegion m δ β := by
  ext r
  constructor
  · rintro ⟨q, o, h⟩
    obtain ⟨a, rfl⟩ := exists_coeffPoly h.degQ
    obtain ⟨b, rfl⟩ := exists_coeffPoly h.degO
    exact ⟨(a, b, r), h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨coeffPoly m x.1, coeffPoly m x.2.1, hx⟩

theorem lpValues_compact (m : ℕ) (δ β : ℝ) : IsCompact (lpValues m δ β) := by
  rw [lpValues_eq_projection]
  exact (lpRegion_compact m δ β).image continuous_snd.snd

/-- Attainment of (4.4), including the zero-optimum branch. -/
theorem lpValue_attained (m : ℕ) (δ β : ℝ) :
    ∃ q o, LPFeasible m δ β q o (lpValue m δ β) := by
  change lpValue m δ β ∈ lpValues m δ β
  unfold lpValue valueWithZero
  rw [insert_eq_of_mem (lpValues_zero m δ β)]
  exact (lpValues_compact m δ β).sSup_mem ⟨0, lpValues_zero m δ β⟩

end PriceOfLocality
