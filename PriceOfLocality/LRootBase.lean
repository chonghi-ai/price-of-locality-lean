import PriceOfLocality.LBase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Algebraic multiplicities and normalized root products, v7 §5.1. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial ComplexConjugate

theorem near_add_far (s : Multiset ℂ) (R : ℝ) : near s R + far s R = s := by
  simpa only [near, far, not_lt] using
    Multiset.filter_add_not (fun z : ℂ => ‖z‖ < R) s

theorem rootsC_eval_real (B : ℝ[X]) (t : ℝ) :
    (B.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ↑(B.eval t) :=
  eval_map_apply (algebraMap ℝ ℂ) t

theorem rootsC_ne {B : ℝ[X]} (h : 0 < B.eval 0) :
    ∀ z ∈ rootsC B, z ≠ 0 := by
  intro z hz he
  subst z
  have hb : B ≠ 0 := by
    intro hzero
    simp [hzero] at h
  have he : (B.map (algebraMap ℝ ℂ)).eval 0 = 0 :=
    (mem_roots (map_ne_zero hb)).mp hz
  rw [← Complex.ofReal_zero, rootsC_eval_real] at he
  exact (Complex.ofReal_ne_zero.mpr h.ne') he

theorem factors_add (s t : Multiset ℂ) (z : ℂ) :
    factors (s+t) z = factors s z * factors t z := by
  simp [factors]

theorem factors_zero (s : Multiset ℂ) : factors s 0 = 1 := by
  simp [factors]

theorem factors_ne_zero {s : Multiset ℂ} (hs : ∀ w ∈ s, w ≠ 0)
    {z : ℂ} (hz : z ∉ s) : factors s z ≠ 0 := by
  apply Multiset.prod_ne_zero
  rw [Multiset.mem_map]
  rintro ⟨w, hw, he⟩
  have hzw := (div_eq_one_iff_eq (hs w hw)).mp (sub_eq_zero.mp he).symm
  exact hz (hzw.symm ▸ hw)

theorem rootsC_eval {B : ℝ[X]} (h : 0 < B.eval 0) (z : ℂ) :
    (B.map (algebraMap ℝ ℂ)).eval z = ↑(B.eval (0:ℝ)) * factors (rootsC B) z := by
  have hf := (IsAlgClosed.splits (B.map (algebraMap ℝ ℂ))).eval_eq_prod_roots
  rw [← rootsC_eval_real, Complex.ofReal_zero, hf, hf, mul_assoc]
  congr 1
  unfold factors rootsC
  rw [← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro w hw
  have hw0 := rootsC_ne h w hw
  field_simp
  ring

theorem rootsC_conj (B : ℝ[X]) : (rootsC B).map conj = rootsC B := by
  let p := B.map (algebraMap ℝ ℂ)
  have h : p.map (conj : ℂ →+* ℂ) = p := by
    ext i
    simp [p, coeff_map]
  exact ((IsAlgClosed.splits p).roots_map conj).symm.trans (congrArg roots h)

theorem near_conj {s : Multiset ℂ} (hs : s.map conj = s) (R : ℝ) :
    (near s R).map conj = near s R := by
  change _ = s.filter _
  conv_rhs => rw [← hs]
  rw [Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr (by intro x _; simp)

theorem far_conj {s : Multiset ℂ} (hs : s.map conj = s) (R : ℝ) :
    (far s R).map conj = far s R := by
  change _ = s.filter _
  conv_rhs => rw [← hs]
  rw [Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr (by intro x _; simp)

end PriceOfLocality.Lower
