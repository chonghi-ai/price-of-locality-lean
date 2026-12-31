import PriceOfLocality.Batch02
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! Full-circle real trigonometric polynomials and their reflection averages. -/

noncomputable section
namespace PriceOfLocality

open Polynomial

/-- Finite real linear combinations of the sine and cosine modes of frequencies
0 through m. The constant function 1 is the cosine mode at frequency 0. -/
inductive Trig (m : ℕ) : (ℝ → ℝ) → Prop
  | cos (k : ℕ) (hk : k ≤ m) : Trig m (fun x => Real.cos (k * x))
  | sin (k : ℕ) (hk : k ≤ m) : Trig m (fun x => Real.sin (k * x))
  | add {f g : ℝ → ℝ} (hf : Trig m f) (hg : Trig m g) : Trig m (fun x => f x + g x)
  | scale {f : ℝ → ℝ} (hf : Trig m f) (a : ℝ) : Trig m (fun x => a * f x)

variable {m : ℕ} {f : ℝ → ℝ}

theorem Trig.continuous (h : Trig m f) : Continuous f := by
  induction h with
  | cos k _ => exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  | sin k _ => exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
  | add _ _ hf hg => exact hf.add hg
  | scale _ _ hf => exact continuous_const.mul hf

theorem Trig.periodic (h : Trig m f) : Function.Periodic f (2 * Real.pi) := by
  induction h with
  | cos k _ =>
    intro x
    simp only [mul_add, Real.cos_add_nat_mul_two_pi]
  | sin k _ =>
    intro x
    simp only [mul_add, Real.sin_add_nat_mul_two_pi]
  | add _ _ hf hg => exact fun x => congrArg₂ (· + ·) (hf x) (hg x)
  | scale _ a hf => exact fun x => congrArg (a * ·) (hf x)

/-- Reflection removes the sine modes. Each remaining cosine mode has a
Chebyshev representative at exactly its own degree. -/
theorem Trig.evenPart (h : Trig m f) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧
      ∀ x : ℝ, p.eval (Real.cos x) = (f x + f (-x)) / 2 := by
  induction h with
  | cos k hk =>
    refine ⟨Chebyshev.T ℝ k, by simpa using hk, fun x => ?_⟩
    simp only [Chebyshev.T_real_cos, Int.cast_natCast, mul_neg, Real.cos_neg]
    ring
  | sin k _ =>
    refine ⟨0, by simp, fun x => ?_⟩
    simp
  | add _ _ hf hg =>
    obtain ⟨p, hp, he⟩ := hf
    obtain ⟨q, hq, hd⟩ := hg
    refine ⟨p + q, (natDegree_add_le p q).trans (max_le hp hq), fun x => ?_⟩
    rw [eval_add, he, hd]
    ring
  | scale _ a hf =>
    obtain ⟨p, hp, he⟩ := hf
    refine ⟨C a * p, (natDegree_C_mul_le a p).trans hp, fun x => ?_⟩
    rw [eval_mul, eval_C, he]
    ring

/-- Conversely, subtract the highest Chebyshev mode with the same leading
coefficient, then induct on the strictly smaller polynomial degree. -/
theorem trig_of_poly {p : Polynomial ℝ} (hp : p.natDegree ≤ m) :
    Trig m (fun x => p.eval (Real.cos x)) := by
  induction p using (degree_lt_wf (R := ℝ)).induction with
  | h p ih =>
    by_cases hz : p = 0
    · subst p
      simpa using Trig.sin 0 (Nat.zero_le m)
    let t := Chebyshev.T ℝ (p.natDegree : ℤ)
    have hlt : t.leadingCoeff ≠ 0 := by
      simp only [t, Chebyshev.leadingCoeff_T]
      exact pow_ne_zero _ two_ne_zero
    let a := p.leadingCoeff / t.leadingCoeff
    have ha : a ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hz) hlt
    have hd : p.degree = (C a * t).degree := by
      rw [degree_eq_natDegree hz, degree_C_mul ha]
      simp [t]
    have hlead : p.leadingCoeff = (C a * t).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlt]
    have hlt' := degree_sub_lt hd hz hlead
    have hr := ih (p - C a * t) hlt' ((natDegree_le_natDegree hlt'.le).trans hp)
    have ht : Trig m (fun x => (C a * t).eval (Real.cos x)) := by
      simpa [t] using (Trig.cos p.natDegree hp).scale a
    simpa only [eval_sub, sub_add_cancel] using hr.add ht

end PriceOfLocality
