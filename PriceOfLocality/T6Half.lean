import PriceOfLocality.T6Witness

/-! The half-integer theta constant in the same real nome convention.
At q² the shifted lattice summand is √q · q^(2n(n+1)). -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def theta2 (q : ℝ) : ℝ := 2 * √(√q) * ∑' n : ℕ, q^(n*(n+1))

def thetaHalf (q : ℝ) (n : ℤ) : ℝ := √q * (q^2)^((n*(n+1)).natAbs)

theorem theta2_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ theta2 q := by
  unfold theta2
  exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))

theorem thetaHalf_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (thetaHalf q) (theta2 (q^2)) := by
  have h := theta_square_mem hq
  have hs : Summable (fun n : ℕ => (q^2)^(n*(n+1))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => pow_le_pow_of_le_one h.1.le h.2.le (show n ≤ n*(n+1) by nlinarith))
      (summable_geometric_of_lt_one h.1.le h.2)
  have ha := hs.hasSum.mul_left (√q)
  have hb := HasSum.int_rec ha ha
  rw [theta2,sqrt_sq hq.1.le,mul_assoc,two_mul]
  apply hb.congr_fun
  intro i
  cases i with
  | ofNat n =>
    change thetaHalf q (n:ℤ) = √q*(q^2)^(n*(n+1))
    rw [thetaHalf,← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,Int.natAbs_natCast]
  | negSucc n =>
    change thetaHalf q (Int.negSucc n) = √q*(q^2)^(n*(n+1))
    rw [thetaHalf,show Int.negSucc n = -(n:ℤ)-1 by omega,
      show (-(n:ℤ)-1)*(-(n:ℤ)-1+1)=(n:ℤ)*(n+1) by ring]
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,Int.natAbs_natCast]

theorem thetaHalf_exp (i : ℤ) : ((i*(i+1)).natAbs : ℤ) = i*(i+1) := by
  rw [Int.natCast_natAbs,abs_of_nonneg]
  by_cases h : i < 0
  · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem thetaHalf_pair {q : ℝ} (hq : 0 ≤ q) (i j : ℤ) :
    thetaTerm q (i+j+1) * thetaTerm q (i-j) = thetaHalf q i * thetaHalf q j := by
  unfold thetaTerm thetaHalf
  rw [mul_mul_mul_comm (√q),mul_self_sqrt hq,← pow_add,← pow_add,←pow_mul,←pow_succ']
  congr 1
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one,
    thetaHalf_exp]
  simp only [Int.natCast_natAbs,sq_abs]
  ring

end PriceOfLocality.Ell
