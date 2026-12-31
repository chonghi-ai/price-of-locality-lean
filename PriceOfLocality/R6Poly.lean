import PriceOfLocality.Trig
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real Set Filter Topology

theorem wronskian_lower {P Q E : ℝ[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hid : derivative P * Q - P * derivative Q = derivative E * (P * Q)) :
    derivative E = 0 := by
  by_contra he
  have h₁ (A B : ℝ[X]) (ha : A ≠ 0) (hb : B ≠ 0) :
      (derivative A * B).degree < (A * B).degree := by
    by_cases hd : derivative A = 0
    · rw [hd,zero_mul,degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (mul_ne_zero ha hb))
    have hn : A.natDegree ≠ 0 := by
      intro H
      exact hd ((congrArg derivative (eq_C_of_natDegree_eq_zero H)).trans derivative_C)
    rw [degree_eq_natDegree (mul_ne_zero hd hb),degree_eq_natDegree (mul_ne_zero ha hb),
      natDegree_mul hd hb,natDegree_mul ha hb]
    exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_right (natDegree_derivative_lt hn) _)
  have h₂ : (derivative E * (P * Q)).degree < (P * Q).degree := by
    rw [← hid]
    apply lt_of_le_of_lt (degree_sub_le _ _)
    exact max_lt (h₁ P Q hp hq) (by simpa only [mul_comm (derivative Q) P,mul_comm Q P] using (h₁ Q P hq hp))
  have h₃ := degree_eq_natDegree he
  rw [degree_mul,h₃,degree_eq_natDegree (mul_ne_zero hp hq),← Nat.cast_add] at h₂
  exact (not_lt_of_ge (Nat.le_add_left _ _)) (WithBot.coe_lt_coe.mp h₂)

theorem exp_poly_const {P Q E : ℝ[X]} (hq : Q ≠ 0)
    (h : ∀ x, P.eval (cos x) = exp (E.eval (cos x)) * Q.eval (cos x)) :
    ∃ a, ∀ x, E.eval x = a := by
  have ht (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : P.eval t = exp (E.eval t) * Q.eval t := by
    obtain ⟨x,rfl⟩ := Real.surjOn_cos.subset_range (Ioo_subset_Icc_self ht)
    exact h x
  have hi := Set.Ioo_infinite (show (-1:ℝ) < 1 by norm_num)
  have hp : P ≠ 0 := by
    intro he
    apply hq
    apply eq_of_infinite_eval_eq
    apply hi.mono
    intro x hx
    have HH := ht x hx
    rw [he,eval_zero] at HH
    exact (mul_eq_zero.mp HH.symm).resolve_left (exp_pos _).ne' |>.trans (eval_zero.symm)
  have hd : derivative P * Q - P * derivative Q = derivative E * (P * Q) := by
    apply eq_of_infinite_eval_eq
    apply hi.mono
    intro t hmem
    have hh : (fun x => P.eval x) =ᶠ[𝓝 t] (fun x => exp (E.eval x) * Q.eval x) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hmem) fun x hx => ht x hx
    have hder := (P.hasDerivAt t).unique ((((E.hasDerivAt t).exp).mul
      (Q.hasDerivAt t)).congr_of_eventuallyEq hh)
    simp only [mem_setOf_eq,eval_mul,eval_sub,hder,ht t hmem]
    ring
  exact ⟨E.coeff 0, fun x => (congrArg (fun p : ℝ[X] => p.eval x)
    (eq_C_of_derivative_eq_zero (wronskian_lower hp hq hd))).trans eval_C⟩

end PriceOfLocality.RingCAR
