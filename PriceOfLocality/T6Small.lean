import PriceOfLocality.T6Product
import PriceOfLocality.T6Dup

/-! Bounds at the cusp from the first coefficient and geometric majorants. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

theorem thetaRatio_mem {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    thetaRatio q ∈ Ioo (0:ℝ) 1 := by
  have hh : 0 < -2 * log q := mul_pos_of_neg_of_neg (by norm_num) (log_neg hq.1 hq.2)
  have e := grid_ratio thetaProduct_proved hh
  rw [show -(-2*log q/2)=log q by ring,exp_log hq.1] at e
  rw [←e]
  exact ⟨U1.ripple_pos hh, U1.ripple_lt_one hh⟩

theorem theta_geometric {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : q ≤ 1/2) :
    (∑' n : ℕ, q ^ ((n+1)^2)) ≤ 2*q := by
  have a := (theta_series hq).1
  have b := (hasSum_geometric_of_lt_one hq.1.le hq.2).mul_right q
  refine le_trans (a.tsum_le_tsum (fun n => ?_) b.summable) ?_
  · rw [← pow_succ]
    exact pow_le_pow_of_le_one hq.1.le hq.2.le (by nlinarith)
  · rw [b.tsum_eq,inv_mul_le_iff₀ (sub_pos.mpr hq.2)]
    nlinarith [hq.1]

theorem theta_small {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : q ≤ 1/2) :
    q ≤ 1 - thetaRatio q ∧ 1 - thetaRatio q ≤ 8*q := by
  have h := (theta_series hq).1
  have k := (theta_series hq).2.1
  have u := theta_geometric hq hs
  have p := hq.1
  have a : 1 ≤ theta3 q := by
    unfold theta3
    have v : 0 ≤ ∑' n : ℕ, q^((n+1)^2) := tsum_nonneg (fun _ => by positivity)
    linarith
  have b : theta3 q ≤ 3 := by unfold theta3; linarith
  let d := fun n : ℕ => q^((n+1)^2) - (-1:ℝ)^(n+1)*q^((n+1)^2)
  have e : theta3 q - theta4 q = 2 * ∑' n, d n := by
    unfold d theta3 theta4
    rw [h.tsum_sub k]; ring
  have he (n : ℕ) : 0 ≤ d n ∧ d n ≤ 2*q^((n+1)^2) := by
    unfold d
    have ha : 0 ≤ q^((n+1)^2) := by positivity
    rcases Nat.even_or_odd (n+1) with hi|hi
    · rw [hi.neg_one_pow]
      constructor <;> linarith
    · rw [hi.neg_one_pow]
      constructor <;> linarith
  have ld : 2*q ≤ ∑' n, d n := by
    have hl : d 0 ≤ ∑' n, d n :=
      (h.sub k).le_tsum 0 (fun i _ => (he i).1)
    unfold d at *
    norm_num at hl
    linarith
  have ud : ∑' n, d n ≤ 4*q := by
    refine le_trans ((h.sub k).tsum_le_tsum (fun n => (he n).2) (h.mul_left 2)) ?_
    rw [tsum_mul_left]
    linarith
  rw [thetaRatio,←div_self (theta_series hq).2.2.ne',←sub_div]
  rw [le_div_iff₀ (theta_series hq).2.2,div_le_iff₀ (theta_series hq).2.2]
  constructor <;> nlinarith

theorem theta_fourth {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : q ≤ 1/2) :
    q ≤ 1 - thetaRatio q ^ 4 ∧ 1 - thetaRatio q ^ 4 ≤ 32*q := by
  obtain ⟨hl, hu⟩ := theta_small hq hs
  obtain ⟨hp, hm⟩ := thetaRatio_mem hq
  constructor
  · exact hl.trans (sub_le_sub_left (pow_le_of_le_one hp.le hm.le (by decide)) 1)
  · have hs2 := pow_le_one₀ hp.le hm.le (n := 2)
    have hs3 := pow_le_one₀ hp.le hm.le (n := 3)
    have hb : 1 + thetaRatio q + thetaRatio q^2 + thetaRatio q^3 ≤ 4 := by
      linarith [hs2,hs3]
    nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hm.le)]

end PriceOfLocality.Ell
