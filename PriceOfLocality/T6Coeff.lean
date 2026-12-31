import PriceOfLocality.T6Poly

/-! Right half of the symmetric finite coefficient array. -/
noncomputable section
namespace PriceOfLocality.Ell
open Polynomial Set

def thetaWeight (q : ℝ) (M n : ℕ) : ℝ :=
  q^(n^2) * ∏ j ∈ Finset.range n, (1-q^(2*(M-j))) / (1-q^(2*(M+j+1)))

theorem thetaWeight_succ (q : ℝ) (M n : ℕ) :
    thetaWeight q M (n+1) =
    thetaWeight q M n * q^(2*n+1) * (1-q^(2*(M-n))) / (1-q^(2*(M+n+1))) := by
  unfold thetaWeight
  rw [show (n+1)^2=n^2+(2*n+1) by ring,pow_add,Finset.prod_range_succ]
  ring

theorem thetaWeight_of_lt {q : ℝ} {M n : ℕ} (hn : M < n) :
    thetaWeight q M n = 0 := by
  unfold thetaWeight
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp), mul_zero]

theorem thetaPoly_recurrence {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (M n : ℕ)
    (hn : n ≤ M) :
    (thetaPoly q M).coeff (M+(n+1)) =
      (thetaPoly q M).coeff (M+n) * q^(2*n+1) * (1-q^(2*(M-n))) /
        (1-q^(2*(M+n+1))) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff (M+n+1)) (thetaPoly_shift q M)
  dsimp only at h
  rw [add_mul,coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul,thetaCoeff_shift,
    coeff_C_mul,thetaCoeff_shift,coeff_C_mul,add_mul,one_mul,coeff_add,
    mul_assoc,coeff_C_mul,coeff_X_mul] at h
  have hp := hq.1
  have hd := sub_pos.mpr (pow_lt_one₀ hp.le hq.2 (by omega : 2*(M+n+1) ≠ 0))
  rw [eq_div_iff hd.ne', ←Nat.add_assoc]
  apply mul_left_cancel₀ (show q^(2*M) ≠ 0 by positivity)
  rw [←pow_mul,←pow_mul] at h
  have ev : q^(2*M) = q^(2*n) * q^(2*(M-n)) := by rw [← pow_add]; congr 1;omega
  rw [show 2*(M+n)=2*M+2*n by ring, pow_add, pow_succ q (2*M)] at h
  rw [pow_succ q (2*n)]
  linear_combination -h - q^(2*M) * q * (thetaPoly q M).coeff (M+n) * ev

theorem thetaPoly_right {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (M n : ℕ) :
    (thetaPoly q M).coeff (M+n) = (thetaPoly q M).coeff M * thetaWeight q M n := by
  induction n with
  | zero => simp [thetaWeight]
  | succ n ih =>
    by_cases hn : n ≤ M
    · rw [thetaPoly_recurrence hq M n hn,ih,thetaWeight_succ]; ring
    · rw [thetaWeight_of_lt (by omega),mul_zero]
      exact coeff_eq_zero_of_natDegree_lt ((thetaPoly_degree q M).trans_lt (by omega))

theorem thetaPoly_left {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (M n : ℕ) (hn : n ≤ M) :
    (thetaPoly q M).coeff (M-n) = (thetaPoly q M).coeff M * thetaWeight q M n := by
  rw [←thetaPoly_right hq M n]
  conv_rhs => rw [←thetaPoly_reflect q M, coeff_reflect, revAt_le (by omega),
    show 2*M-(M+n)=M-n by omega]

theorem thetaWeight_le {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (M n : ℕ) :
    |thetaWeight q M n| ≤ q^(n^2) := by
  have h0 := hq.1.le
  have h1 := hq.2.le
  rw [thetaWeight, abs_mul,abs_of_nonneg (pow_nonneg h0 _),Finset.abs_prod]
  apply mul_le_of_le_one_right (pow_nonneg h0 _)
  refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => ?_
  have hd := sub_pos.mpr (pow_lt_one₀ h0 hq.2 (by omega : 2*(M+j+1) ≠ 0))
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) hd.le)]
  exact (div_le_one hd).mpr (sub_le_sub_left (pow_le_pow_of_le_one h0 h1 (by omega)) _)

end PriceOfLocality.Ell
