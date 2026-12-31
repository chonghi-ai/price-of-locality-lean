import PriceOfLocality.LBase
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The interval Bernstein-Walsh estimate needed for (5.3), via the unit disk. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Metric

def diskLift (p : ℂ[X]) (m : ℕ) (w : ℂ) :=
  ∑ i ∈ Finset.range (m+1), p.coeff i * w^(m-i) * ((w^2+1)/2)^i

theorem diskLift_eval (p : ℂ[X]) {m : ℕ} (hm : p.natDegree ≤ m) {w : ℂ} (hw : w ≠ 0) :
    diskLift p m w = w^m * p.eval ((w + w⁻¹)/2) := by
  rw [diskLift, eval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : (w^2+1)/2 = w*((w+w⁻¹)/2) := by field_simp
  rw [he, mul_pow]
  calc
    _ = p.coeff i * (w^(m-i)*w^i) * ((w+w⁻¹)/2)^i := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi']; ring

theorem diskLift_bound {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖diskLift (B.map (algebraMap ℝ ℂ)) m w‖ ≤ 1 := by
  have hd : Differentiable ℂ (diskLift (B.map (algebraMap ℝ ℂ)) m) := by
    unfold diskLift
    fun_prop
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := 1)) hd.diffContOnCl ?_ ?_
  · rw [frontier_ball _ one_ne_zero]
    intro u hu
    have h : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hv := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
    have hx : (u+u⁻¹)/2 = algebraMap ℝ ℂ u.re := by
      rw [Complex.inv_eq_conj h,Complex.add_conj]
      change ((↑(2 * u.re) : ℂ) / 2) = ↑u.re
      push_cast
      ring
    have ht := (Complex.abs_re_le_norm u).trans h.le
    rw [diskLift_eval _ (natDegree_map_le.trans hm) hv, hx, eval_map_apply,
        norm_mul, norm_pow, h, one_pow, one_mul]
    change ‖((B.eval u.re : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hb _ (abs_le.mp ht)
  · simpa [closure_ball _ one_ne_zero,Metric.mem_closedBall] using hw

theorem disk_preimage (z : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ (w+w⁻¹)/2 = z := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-1) (show 0 < 2 by decide)
  have hp : (z+r)*(z-r) = 1 := by linear_combination -hr
  have aux : ∀ u v : ℂ, u*v = 1 → u+v=2*z → ‖u‖ ≤ 1 →
      ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ (w+w⁻¹)/2 = z := by
    intro u v h e h1
    have hn : u ≠ 0 := left_ne_zero_of_mul_eq_one h
    exact ⟨u, hn, h1, by rw [inv_eq_of_mul_eq_one_right h, e]; ring⟩
  by_cases h : ‖z+r‖ ≤ 1
  · exact aux _ _ hp (by ring) h
  apply aux _ _ ((mul_comm _ _).trans hp) (by ring)
  have ht := congrArg norm hp
  rw [norm_mul, norm_one] at ht
  nlinarith [norm_nonneg (z-r)]

theorem bernstein {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) (z : ℂ) :
    ‖(B.map (algebraMap ℝ ℂ)).eval z‖ ≤ Real.exp (m * ‖z‖) := by
  obtain ⟨w,hw,h1,hz⟩ := disk_preimage z
  have hd := diskLift_bound hm hb h1
  rw [diskLift_eval _ (natDegree_map_le.trans hm) hw, hz, norm_mul, norm_pow] at hd
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hi : ‖w‖⁻¹ ≤ Real.exp ‖z‖ := by
    have hk := norm_sub_norm_le w⁻¹ (-w)
    rw [norm_inv, norm_neg, sub_neg_eq_add, add_comm w⁻¹, (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mp hz,
      norm_mul, Complex.norm_two] at hk
    have he := Real.self_le_sinh_iff.mpr (norm_nonneg z)
    rw [Real.sinh_eq, Real.exp_neg] at he
    by_contra! hg
    have hh : ‖w‖ < (Real.exp ‖z‖)⁻¹ := by
      simpa only [inv_inv] using (inv_lt_inv₀ (inv_pos.mpr hp) (Real.exp_pos ‖z‖)).mpr hg
    linarith
  rw [Real.exp_nat_mul]
  apply le_trans _ (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi m)
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hp m), mul_comm]
  exact hd

end PriceOfLocality.Lower
