import PriceOfLocality.Trig
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! Distinct zeros in Lemma 3.7. The descending order matches the
cosines encountered along the positive half of the momentum grid. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Real Polynomial

theorem rolle_chain {n : ℕ} {f g : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (g x) x) {z : Fin (n+1) → ℝ}
    (hz : StrictAnti z) (he : ∀ i, f (z i) = 0) :
    ∃ w : Fin n → ℝ, StrictAnti w ∧ ∀ i, g (w i) = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h (i : Fin n) : ∃ c ∈ Set.Ioo (z i.succ) (z i.castSucc), g c = 0 :=
    exists_hasDerivAt_eq_zero (hz Fin.castSucc_lt_succ) hc.continuousOn
      ((he i.succ).trans (he i.castSucc).symm) (fun x _ => hd x)
  choose w hw hew using h
  refine ⟨w, ?_, hew⟩
  intro i j hij
  exact (hw j).2.trans_le ((hz.antitone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hw i).1.le)

def twist (a : ℝ) (q : ℝ[X]) := derivative q + C a * q

theorem twist_degree (a : ℝ) (q : ℝ[X]) : (twist a q).natDegree ≤ q.natDegree :=
  (natDegree_add_le _ _).trans (max_le
    ((natDegree_derivative_le q).trans (Nat.sub_le _ _)) (natDegree_C_mul_le a q))

theorem twist_injective_zero {a : ℝ} (ha : a ≠ 0) {q : ℝ[X]}
    (h : twist a q = 0) : q = 0 := by
  have ht := congrArg (fun p : ℝ[X] => p.coeff q.natDegree) h
  simp only [twist, coeff_add, coeff_derivative, coeff_C_mul, coeff_natDegree,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self q.natDegree),
    zero_mul, zero_add, coeff_zero] at ht
  exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left ha)

/-- Differentiating once decreases the available polynomial degree on the left.
The right-hand side remains exponential times a polynomial. -/
theorem exp_step {a : ℝ} {n : ℕ} {p q : ℝ[X]} {z : Fin (n+1) → ℝ} (hz : StrictAnti z)
    (he : ∀ i, p.eval (z i) = exp (a*z i) * q.eval (z i)) :
    ∃ w : Fin n → ℝ, StrictAnti w ∧
      ∀ i, (derivative p).eval (w i) = exp (a*w i) * (twist a q).eval (w i) := by
  have hd (x : ℝ) : HasDerivAt (fun y => p.eval y - exp (a*y) * q.eval y)
      ((derivative p).eval x - exp (a*x) * (twist a q).eval x) x := by
    have h := (p.hasDerivAt x).sub
      ((((hasDerivAt_id' x).const_mul a).exp).mul (q.hasDerivAt x))
    simp only [twist, eval_add, eval_mul, eval_C]
    convert h using 1
    ring
  obtain ⟨w,hw,he'⟩ := rolle_chain hd hz (fun i => sub_eq_zero.mpr (he i))
  exact ⟨w,hw,fun i => sub_eq_zero.mp (he' i)⟩

/-- At least d+k+2 distinct zeros force the exponential coefficient to vanish.
Induction on k plays the role of k+1 successive applications of Rolle. -/
theorem exp_factor_zero {a : ℝ} (ha : a ≠ 0) {d k : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ k) (hq : q.natDegree ≤ d)
    {z : Fin (d+k+2) → ℝ} (hz : StrictAnti z)
    (he : ∀ i, p.eval (z i) = exp (a*z i) * q.eval (z i)) : q = 0 := by
  induction k generalizing p q with
  | zero =>
    obtain ⟨w, hw, hew⟩ := exp_step hz he
    have hp0 := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero hp)
    apply twist_injective_zero ha
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hw.injective ?_ ?_
    · intro i
      have ht := hew i
      rw [hp0, eval_zero] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_left (exp_pos _).ne'
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le ((twist_degree a q).trans hq)
  | succ k ih =>
    obtain ⟨w, hw, hew⟩ := exp_step hz he
    have hp' : (derivative p).natDegree ≤ k :=
      (natDegree_derivative_le p).trans (by omega)
    exact twist_injective_zero ha
      (ih hp' ((twist_degree a q).trans hq) hw hew)

theorem distinct_zeros {a : ℝ} (ha : a ≠ 0) {d : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    {z : Fin (2*d+2) → ℝ} (hz : StrictAnti z)
    (he : ∀ i, p.eval (z i) = exp (a*z i) * q.eval (z i)) : p = 0 ∧ q = 0 := by
  revert z
  rw [two_mul]
  intro z hz he
  have hq0 := exp_factor_zero ha hp hq hz he
  refine ⟨eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hz.injective ?_ ?_, hq0⟩
  · intro i
    rw [he, hq0, eval_zero, mul_zero]
  · rw [Fintype.card_fin]
    omega

end PriceOfLocality.RingCAR
