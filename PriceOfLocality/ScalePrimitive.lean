import PriceOfLocality.Batch04
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Polynomial primitive vanishing at the origin for the change of scale in Lemma 6.6. -/
noncomputable section
namespace PriceOfLocality
open Polynomial Set

theorem exists_scalePrimitive (K : Polynomial ℝ) :
    ∃ F : Polynomial ℝ, derivative F = K ∧ F.eval 0 = 0 := by
  induction K using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP,eP⟩ := hp
    obtain ⟨Q,hQ,eQ⟩ := hq
    exact ⟨P+Q, by rw [map_add,hP,hQ], by rw [eval_add,eP,eQ,add_zero]⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a / ((n+1 : ℕ) : ℝ)), ?_, ?_⟩
    · rw [derivative_monomial, Nat.add_sub_cancel, div_mul_cancel₀ _ (by positivity)]
    · simp [eval_monomial]

def scalePrimitive (K : Polynomial ℝ) : Polynomial ℝ := (exists_scalePrimitive K).choose

theorem scalePrimitive_spec (K : Polynomial ℝ) :
    derivative (scalePrimitive K) = K ∧ (scalePrimitive K).eval 0 = 0 :=
  (exists_scalePrimitive K).choose_spec

theorem scalePrimitive_degree {K : Polynomial ℝ} (h0 : K.eval 0 = 1) :
    (scalePrimitive K).natDegree = K.natDegree + 1 := by
  have hn : (scalePrimitive K).natDegree ≠ 0 := by
    intro h
    have e := derivative_of_natDegree_zero h
    rw [(scalePrimitive_spec K).1] at e
    simp [e] at h0
  have h := natDegree_eq_of_degree_eq_some
    (degree_derivative_eq _ (Nat.pos_of_ne_zero hn))
  rw [(scalePrimitive_spec K).1] at h
  omega

theorem scalePrimitive_sub (K : Polynomial ℝ) (a b : ℝ) :
    (scalePrimitive K).eval b - (scalePrimitive K).eval a = ∫ x in a..b, K.eval x := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (K.continuous.intervalIntegrable a b)
  intro x _
  simpa only [(scalePrimitive_spec K).1] using (scalePrimitive K).hasDerivAt x

theorem scalePrimitive_eval (K : Polynomial ℝ) (b : ℝ) :
    (scalePrimitive K).eval b = ∫ x in (0:ℝ)..b, K.eval x := by
  simpa only [(scalePrimitive_spec K).2, sub_zero] using scalePrimitive_sub K 0 b

theorem scalePrimitive_odd {K : Polynomial ℝ} (he : ∀ x : ℝ, K.eval (-x) = K.eval x)
    (t : ℝ) : (scalePrimitive K).eval (-t) = -(scalePrimitive K).eval t := by
  have a := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun x => K.eval x)
  simp only [he,neg_zero] at a
  rw [scalePrimitive_eval, scalePrimitive_eval, a, intervalIntegral.integral_symm]

/-- A flat interval would make the entire polynomial constant. -/
theorem scalePrimitive_strict {K : Polynomial ℝ} (h0 : K.eval 0 = 1)
    (hn : ∀ t : ℝ, 0 ≤ K.eval t) : StrictMono (fun t => (scalePrimitive K).eval t) := by
  have hm : Monotone (fun t => (scalePrimitive K).eval t) := by
    intro a b hab
    apply sub_nonneg.mp
    rw [scalePrimitive_sub]
    exact intervalIntegral.integral_nonneg_of_forall hab hn
  intro a b hab
  refine lt_of_le_of_ne (hm hab.le) ?_
  intro he
  have ec : scalePrimitive K = C ((scalePrimitive K).eval a) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite hab).mono
    intro t ht
    change (scalePrimitive K).eval t = _
    rw [eval_C]
    exact le_antisymm ((hm ht.2.le).trans he.ge) (hm ht.1.le)
  have hd := scalePrimitive_degree h0
  rw [ec,natDegree_C] at hd
  omega

theorem scalePrimitive_bounds {K : Polynomial ℝ} {A : ℝ}
    (hb : ∀ u ∈ Icc (0:ℝ) 1, 1 - A*u^2 ≤ K.eval u ∧ K.eval u ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t - A/3*t^3 ≤ (scalePrimitive K).eval t ∧ (scalePrimitive K).eval t ≤ t := by
  have hi := K.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have h₁ := (continuous_const (y := (1:ℝ))).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have h₂ : IntervalIntegrable (fun x : ℝ => A*x^2) MeasureTheory.volume 0 t := (continuous_const (y := A) |>.mul (continuous_id'.pow 2)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 t
  have H (x : ℝ) (hx : x ∈ Icc (0:ℝ) t) := hb x ⟨hx.1,hx.2.trans ht.2⟩
  rw [scalePrimitive_eval]
  constructor
  · have h := intervalIntegral.integral_mono_on ht.1 (h₁.sub h₂) hi (fun x hx => (H x hx).1)
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_pow] at h
    norm_num [smul_eq_mul] at h
    linarith
  · have h := intervalIntegral.integral_mono_on ht.1 hi h₁ (fun x hx => (H x hx).2)
    simpa [intervalIntegral.integral_const] using h

end PriceOfLocality
