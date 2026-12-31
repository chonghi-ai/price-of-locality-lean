import PriceOfLocality.ZRolle
import PriceOfLocality.ZNodes

/-! Scalar part of Theorem 3.8, including the endpoint N = 4m+2. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Real Polynomial

theorem nonnegative_evenPart {m : ℕ} {G : ℝ → ℝ}
    (hg : Trig m G) (hg0 : ∀ x, 0 ≤ G x) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ (∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ p.eval t) ∧
      ∀ x, p.eval (cos x) = (G x + G (-x))/2 := by
  obtain ⟨p,hp,he⟩ := hg.evenPart
  refine ⟨p,hp,?_,he⟩
  intro t ht
  obtain ⟨x,rfl⟩ := Real.surjOn_cos.subset_range ht
  rw [he]
  exact div_nonneg (add_nonneg (hg0 x) (hg0 (-x))) (by norm_num)

theorem from_even_zero {G : ℝ → ℝ} (hg0 : ∀ x, 0 ≤ G x)
    (he : ∀ x, (0 : ℝ[X]).eval (cos x) = (G x + G (-x))/2) :
    ∀ x, G x = 0 := by
  intro x
  have h := he x
  rw [eval_zero] at h
  linarith [hg0 x,hg0 (-x)]

/-- The balance relation is needed only at the momenta. To recover
individual rates from their averages, positivity is used on the full circle. -/
theorem ring_obstruction {N m : ℕ} (hN : 4*m+2 ≤ N) {β : ℝ} (hb : 0 < β)
    {G L : ℝ → ℝ} (hg : Trig m G) (hl : Trig m L)
    (hg0 : ∀ x, 0 ≤ G x) (hl0 : ∀ x, 0 ≤ L x)
    (hbal : ∀ i : Fin N, L (angle i) = Real.exp (2*β*Real.cos (angle i))*G (angle i)) :
    (∀ x, G x = 0) ∧ (∀ x, L x = 0) := by
  obtain ⟨p,hp,_,he⟩ := nonnegative_evenPart hg hg0
  obtain ⟨q,hq,_,hf⟩ := nonnegative_evenPart hl hl0
  have hpq (i : Fin N) :
      q.eval (cos (angle i)) = exp (2*β*cos (angle i)) * p.eval (cos (angle i)) := by
    have ha := hbal (reflected i)
    rw [reflected_cos, reflected_periodic hl.periodic, reflected_periodic hg.periodic] at ha
    rw [he, hf, hbal, ha]
    ring
  have hn : 2*(2*m+1) ≤ N := by omega
  have hz := first_cosines (by omega : 0 < N) hn
  obtain ⟨hq0,hp0⟩ := distinct_zeros (by positivity : 0 < 2*β).ne' hq hp hz
    (fun i => hpq (firstIndices (by omega) hn i))
  subst p
  subst q
  exact ⟨from_even_zero hg0 he, from_even_zero hl0 hf⟩

end PriceOfLocality.RingCAR
