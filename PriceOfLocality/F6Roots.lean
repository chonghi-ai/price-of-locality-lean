import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Conjugate roots of a polynomial real and nonnegative on the real line.
At a real root, the quotient by its linear factor changes sign. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial ComplexConjugate Filter Topology Set

def mirror (p : ℂ[X]) := p.map (conj : ℂ →+* ℂ)

theorem mirror_eval (p : ℂ[X]) (t : ℝ) :
    (mirror p).eval (t:ℂ) = conj (p.eval (t:ℂ)) := by
  have h := eval_map_apply (p := p) (conj : ℂ →+* ℂ) (t:ℂ)
  simpa only [mirror,Complex.conj_ofReal] using h

theorem mirror_fixed {p : ℂ[X]} (hp : ∀ t : ℝ, (p.eval (t:ℂ)).im = 0) :
    mirror p = p := by
  apply eq_of_infinite_eval_eq
  apply (infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t,rfl⟩
  exact (mirror_eval p t).trans (Complex.conj_eq_iff_im.mpr (hp t))

theorem mirror_mul (p q : ℂ[X]) : mirror (p*q) = mirror p * mirror q :=
  Polynomial.map_mul _

theorem mirror_linear (z : ℂ) : mirror (X-C z) = X-C (conj z) := by
  simp [mirror]

theorem mirror_cancel {p q : ℂ[X]} (hp : mirror p = p) (hp' : p ≠ 0)
    (h : mirror (p*q) = p*q) : mirror q = q := by
  rw [mirror_mul,hp] at h
  exact mul_left_cancel₀ hp' h

theorem eval_re_limit (q : ℂ[X]) (r : ℝ) (s : Set ℝ) :
    Tendsto (fun t : ℝ => (q.eval (t:ℂ)).re) (𝓝[s] r) (𝓝 (q.eval (r:ℂ)).re) :=
  tendsto_nhdsWithin_of_tendsto_nhds
    ((Complex.continuous_re.comp (q.continuous.comp Complex.continuous_ofReal)).tendsto r)

theorem real_root_twice {q : ℂ[X]} {r : ℝ}
    (he : mirror ((X-C (r:ℂ))*q) = (X-C (r:ℂ))*q)
    (hn : ∀ t : ℝ, 0 ≤ (((X-C (r:ℂ))*q).eval (t:ℂ)).re) :
    q.eval (r:ℂ) = 0 := by
  have h (t : ℝ) : 0 ≤ (t-r)*(q.eval (t:ℂ)).re := by
    simpa [Complex.mul_re] using hn t
  have hq : mirror q = q :=
    mirror_cancel (by rw [mirror_linear,Complex.conj_ofReal]) (X_sub_C_ne_zero _) he
  apply Complex.ext
  · apply le_antisymm
    · apply le_of_tendsto (eval_re_limit q r (Iio r))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact nonpos_of_mul_nonneg_right (h t) (sub_neg.mpr ht)
    · apply ge_of_tendsto (eval_re_limit q r (Ioi r))
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact nonneg_of_mul_nonneg_right (h t) (sub_pos.mpr ht)
  · exact Complex.conj_eq_iff_im.mp ((mirror_eval q r).symm.trans
      (congrArg (fun p : ℂ[X] => p.eval (r:ℂ)) hq))

theorem paired_root {z : ℂ} {q : ℂ[X]}
    (he : mirror ((X-C z)*q) = (X-C z)*q)
    (hn : ∀ t : ℝ, 0 ≤ (((X-C z)*q).eval (t:ℂ)).re) :
    q.eval (conj z) = 0 := by
  by_cases h : conj z = z
  · rw [h]
    obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp h
    exact real_root_twice he hn
  · have he' := congrArg (fun p : ℂ[X] => p.eval (conj z)) he
    simp only [mirror_mul,mirror_linear,eval_mul,eval_sub,eval_X,eval_C,
      sub_self,zero_mul] at he'
    exact (mul_eq_zero.mp he'.symm).resolve_left (sub_ne_zero.mpr h)

end PriceOfLocality.RingCAR
