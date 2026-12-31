import PriceOfLocality.EllBase
import PriceOfLocality.U1Base

/-! Theta constants at zero in the real nome convention. The two classical
inputs are separately named and quantified independently of the grid. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def theta3 (q : ℝ) : ℝ := 1 + 2 * ∑' n : ℕ, q ^ ((n+1)^2)
def theta4 (q : ℝ) : ℝ := 1 + 2 * ∑' n : ℕ, (-1:ℝ)^(n+1) * q ^ ((n+1)^2)
def thetaRatio (q : ℝ) : ℝ := theta4 q / theta3 q

theorem theta_series {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Summable (fun n : ℕ => q ^ ((n+1)^2)) ∧
    Summable (fun n : ℕ => (-1:ℝ)^(n+1) * q ^ ((n+1)^2)) ∧ 0 < theta3 q := by
  have h := hq.1
  have hs : Summable (fun n : ℕ => q ^ ((n+1)^2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun n => pow_le_pow_of_le_one h.le hq.2.le (by nlinarith : n ≤ (n+1)^2))
      (summable_geometric_of_lt_one h.le hq.2)
  refine ⟨hs, Summable.of_norm_bounded hs ?_, ?_⟩
  · intro n
    simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Real.norm_eq_abs,abs_of_pos h,le_refl]
  · have hp : 0 ≤ ∑' n : ℕ, q^((n+1)^2) := tsum_nonneg fun _ => by positivity
    unfold theta3
    positivity

/-- DLMF §20.4, quotient of the two Jacobi products. -/
def thetaProduct : Prop :=
  ∀ q ∈ Ioo (0:ℝ) 1, HasProd
    (fun j : ℕ => ((1-q^(2*j+1))/(1+q^(2*j+1)))^2) (thetaRatio q)

/-- DLMF §22.2, complementary modulus for the nome of k. -/
def thetaNome : Prop :=
  ∀ k ∈ Ioo (0:ℝ) 1, thetaRatio (exp (-2 * mu k)) ^ 2 = compMod k

theorem grid_ratio (hp : thetaProduct) {h : ℝ} (hh : 0 < h) :
    U1.ripple h = thetaRatio (exp (-(h/2))) := by
  have hq : exp (-(h/2)) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
  apply Eq.trans _ (hp _ hq).tprod_eq
  apply tprod_congr
  intro j
  have hpow : (exp (-(h/2))) ^ (2*j+1) = exp (-(((j:ℝ)+1/2)*h)) := by
    rw [← exp_nat_mul]
    push_cast
    ring_nf
  rw [hpow]
  rfl

end PriceOfLocality.Ell
