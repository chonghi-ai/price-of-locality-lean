import PriceOfLocality.Batch03
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Corollary 2.2: existence over the entire range β>1. Oddize a
polynomial approximating the shrunken target and use denominator one. -/
noncomputable section
namespace PriceOfLocality.J2
open Set Real Polynomial

def eligible (δ θ β : ℝ) : Set ℕ :=
  {m | 1 ≤ m ∧ β ^ (-θ) ≤ circValue m δ β}

def minRange (δ θ β : ℝ) : ℕ := sInf (eligible δ θ β)

variable {δ θ β : ℝ}

theorem accuracy_margin {v y : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (hy : |y| ≤ 1/2) (hv : |v - (1-δ)*y| ≤ δ/2) : |v| ≤ 1/2 ∧ |v-y| ≤ δ := by
  have hy1 := mul_le_mul_of_nonneg_left hy hd.le
  have hy2 := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 1-δ)
  constructor
  · have he := abs_sub_abs_le_abs_sub v ((1-δ)*y)
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-δ)] at he
    linarith
  · have he := abs_sub_le v ((1-δ)*y) y
    rw [show (1-δ)*y-y = -(δ*y) by ring, abs_neg, abs_mul, abs_of_pos hd] at he
    linarith

theorem gap_one_pair (hd : 0 < δ) (hu : δ < 1/2) (β : ℝ) :
    ∃ (m : ℕ) (o : ℝ[X]), 1 ≤ m ∧ PolFeasible m δ β 1 o ∧ circValue m δ β = 1 := by
  have hc : Continuous (fun t : ℝ => (1-δ) * target β t) := by
    simp only [target,tanh_eq_sinh_div_cosh]
    exact continuous_const.mul (continuous_const.mul
      ((by fun_prop : Continuous (fun t : ℝ => sinh (β*t))).div
        (by fun_prop) (fun t => (cosh_pos _).ne')))
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hc.continuousOn
    (δ/2) (half_pos hd)
  let o : ℝ[X] := C (1/2 : ℝ) * (p - p.comp (-X))
  have ho (t : ℝ) : o.eval t = (p.eval t - p.eval (-t))/2 := by
    rw [show o = C (1/2 : ℝ) * (p - p.comp (-X)) from rfl, eval_mul,eval_C,eval_sub,eval_comp,eval_neg,eval_X]
    ring
  have hm (t : ℝ) (ht : t ∈ band) :
      |o.eval t| ≤ 1/2 ∧ |o.eval t - target β t| ≤ δ := by
    apply accuracy_margin hd hu
    · rw [target, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      exact mul_le_of_le_one_right (by norm_num) (abs_tanh_lt_one _).le
    · have hn : -t ∈ band := ⟨neg_le_neg ht.2, by simpa using neg_le_neg ht.1⟩
      obtain ⟨h1,h2⟩ := abs_lt.mp (hp t ht)
      have ht' : target β (-t) = -target β t := by rw [target,target,mul_neg,tanh_neg,mul_neg]
      have h3 := hp (-t) hn
      rw [ht'] at h3
      obtain ⟨h4,h5⟩ := abs_lt.mp h3
      rw [ho]
      apply abs_le.mpr
      constructor <;> linarith
  let m := max 1 o.natDegree
  have hf : PolFeasible m δ β 1 o := by
    refine ⟨⟨by simp, le_max_right _ _, by simp, ?_, ?_⟩, by simp, ?_⟩
    · intro t
      rw [ho,ho,neg_neg]
      ring
    · intro t ht
      simpa using (hm t ht).1
    · intro t ht
      simpa using (hm t ht).2
  refine ⟨m,o,le_max_left _ _,hf,?_⟩
  rw [circValue_eq_polValue]
  exact valueWithZero_one (fun _ h => (polValues_mem h).2) ⟨1,o,hf,constant_gap.symm⟩

theorem minRange_spec (hd : 0 < δ) (hu : δ < 1/2) (ht : 0 < θ) (hb : 1 < β) :
    IsLeast (eligible δ θ β) (minRange δ θ β) := by
  obtain ⟨m,_,hm,_,hv⟩ := gap_one_pair hd hu β
  have hn : (eligible δ θ β).Nonempty :=
    ⟨m,hm,(rpow_le_one_of_one_le_of_nonpos hb.le (neg_nonpos.mpr ht.le)).trans hv.ge⟩
  exact ⟨Nat.sInf_mem hn, fun _ h => Nat.sInf_le h⟩

end PriceOfLocality.J2
