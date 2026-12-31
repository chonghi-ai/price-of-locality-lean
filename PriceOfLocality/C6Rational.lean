import PriceOfLocality.C6Balance

/-! Rational functions of exp(ix), with all circle zeros of the denominator
removed.  Cancellation uses continuity on a dense set at each linear factor. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real Polynomial Set

def RationalOnCircle (n : ℝ → ℝ) : Prop :=
  ∃ A B : ℂ[X], ∀ x, B.eval (wave x) ≠ 0 ∧ A.eval (wave x) = (n x:ℂ)*B.eval (wave x)

theorem wave_nonzero (x : ℝ) : wave x ≠ 0 := Complex.exp_ne_zero _

theorem wave_cont : Continuous wave := by unfold wave;fun_prop

theorem wave_dense (z : ℂ) : Dense {x : ℝ | wave x ≠ z} := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro r hr
  by_cases he : wave x = z
  · let t := min r π / 2
    have ht : 0 < t := half_pos (lt_min hr pi_pos)
    have hu : t < r := (half_lt_self (lt_min hr pi_pos)).trans_le (min_le_left r π)
    have hv : t < π := (half_lt_self (lt_min hr pi_pos)).trans_le (min_le_right r π)
    refine ⟨x+t,?_,?_⟩
    · intro h
      have h' : wave t = 1 := by
        apply mul_left_cancel₀ (wave_nonzero x)
        rw [← wave_add,mul_one,he]
        exact h
      have hi := congrArg Complex.im h'
      rw [wave,Complex.exp_ofReal_mul_I_im,Complex.one_im] at hi
      exact (sin_pos_of_pos_of_lt_pi ht hv).ne hi.symm
    · rw [Real.dist_eq,sub_add_cancel_left,abs_neg,abs_of_pos ht]
      exact hu
  · exact ⟨x,he,by simpa using hr⟩

theorem remove_poles {n : ℝ → ℝ} (hn : Continuous n) (k : ℕ) (A B : ℂ[X])
    (hk : B.natDegree ≤ k) (hu : ∃ x, B.eval (wave x) ≠ 0)
    (he : ∀ x, A.eval (wave x) = (n x:ℂ)*B.eval (wave x)) : RationalOnCircle n := by
  induction k using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    by_cases hz : ∀ x, B.eval (wave x) ≠ 0
    · exact ⟨A,B,fun x => ⟨hz x,he x⟩⟩
    push Not at hz
    obtain ⟨a,ha⟩ := hz
    have hb : A.IsRoot (wave a) := by rw [IsRoot,he,ha,mul_zero]
    obtain ⟨P,rfl⟩ := dvd_iff_isRoot.mpr hb
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr (show B.IsRoot (wave a) from ha)
    obtain ⟨x,hx⟩ := hu
    rw [eval_mul] at hx
    have hq : Q.eval (wave x) ≠ 0 := right_ne_zero_of_mul hx
    have hne : Q ≠ 0 := fun h => hq (by simp [h])
    rw [natDegree_mul (X_sub_C_ne_zero _) hne,natDegree_X_sub_C] at hk
    apply ih Q.natDegree (by omega) P Q le_rfl ⟨x,hq⟩
    have h : EqOn (fun y => P.eval (wave y)) (fun y => (n y:ℂ)*Q.eval (wave y))
        {y : ℝ | wave y ≠ wave a} := by
      intro y hy
      apply mul_left_cancel₀ (sub_ne_zero.mpr (show wave y ≠ wave a from hy))
      have e := he y
      rw [eval_mul,eval_mul,eval_sub,eval_C,eval_X,mul_left_comm (n y:ℂ)] at e
      exact e
    exact congrFun (Continuous.ext_on (wave_dense _) (P.continuous.comp wave_cont)
      ((Complex.continuous_ofReal.comp hn).mul (Q.continuous.comp wave_cont)) h)

theorem shift_char {m k : ℕ} (h : k ≤ m) (x : ℝ) :
    wave x ^ m * charW (-(k:ℤ)) x = wave x ^ (m-k) := by
  rw [← wave_pow,charW,← wave_add,← wave_pow,Nat.cast_sub h]
  push_cast
  congr 1
  ring

theorem trig_poly {m : ℕ} {f : ℝ → ℝ} (hf : Trig m f) :
    ∃ P : ℂ[X], ∀ x, P.eval (wave x) = wave x ^ m * (f x:ℂ) := by
  have hs (k : ℕ) (x : ℝ) : wave x ^ m * charW k x = wave x ^ (m+k) := by
    rw [charW,Int.cast_natCast,wave_pow,pow_add]
  induction hf with
  | cos k hk =>
    refine ⟨Polynomial.C (1/2) * (X^(m+k) + X^(m-k)),fun x => ?_⟩
    simp only [eval_mul,eval_C,eval_add,eval_pow,eval_X,char_cos]
    rw [← hs,← shift_char hk]
    ring
  | sin k hk =>
    refine ⟨Polynomial.C (Complex.I/2) * (X^(m-k) - X^(m+k)),fun x => ?_⟩
    simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_X,char_sin]
    rw [← hs,← shift_char hk]
    ring
  | add _ _ a b =>
    obtain ⟨A,hA⟩ := a
    obtain ⟨B,hB⟩ := b
    exact ⟨A+B,fun x => by rw [eval_add,hA,hB,Complex.ofReal_add,mul_add]⟩
  | scale _ c a =>
    obtain ⟨A,hA⟩ := a
    exact ⟨Polynomial.C (c:ℂ) * A,fun x => by rw [eval_mul,eval_C,hA,Complex.ofReal_mul,mul_left_comm]⟩

theorem rational_from_balance {m : ℕ} {n g l : ℝ → ℝ} (hc : Continuous n)
    (hg : Trig m g) (hl : Trig m l) (hu : ¬ ∀ x, g x + l x = 0)
    (he : ∀ x, n x*(g x+l x) = g x) : RationalOnCircle n := by
  obtain ⟨A,hA⟩ := trig_poly hg
  obtain ⟨B,hB⟩ := trig_poly (hg.add hl)
  refine remove_poles hc B.natDegree A B le_rfl ?_ ?_
  · obtain ⟨x,hx⟩ := not_forall.mp hu
    refine ⟨x,?_⟩
    rw [hB]
    exact mul_ne_zero (pow_ne_zero _ (wave_nonzero x)) (Complex.ofReal_ne_zero.mpr hx)
  · intro x
    rw [hA,hB,mul_left_comm (n x:ℂ),← Complex.ofReal_mul,he]

end PriceOfLocality.Chain
