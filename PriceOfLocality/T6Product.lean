import PriceOfLocality.T6Eval
import PriceOfLocality.U1Limits
import Mathlib.Analysis.Normed.Group.Tannery

/-! The quotient of the Jacobi products for every real nome in (0,1).
No identity for elliptic integrals is used. -/
noncomputable section
namespace PriceOfLocality.Ell
open Set Filter Topology Real

theorem thetaWeight_limit {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    Tendsto (fun M => thetaWeight q M n) atTop (𝓝 (q^(n^2))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  have ht (j : ℕ) :
      Tendsto (fun M : ℕ => (1-q^(2*(M-j))) / (1-q^(2*(M+j+1)))) atTop (𝓝 1) := by
    have a : Tendsto (fun M : ℕ => 2*(M-j)) atTop atTop :=
      tendsto_atTop.2 fun i => (eventually_ge_atTop (i+j)).mono fun M hm => by omega
    have b : Tendsto (fun M : ℕ => 2*(M+j+1)) atTop atTop :=
      tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono fun M hm => by omega
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub (h.comp a)).div
        ((tendsto_const_nhds (x := (1:ℝ))).sub (h.comp b)) (by norm_num)
  simpa only [thetaWeight,Finset.prod_const_one,mul_one] using
    (tendsto_const_nhds (x := q^(n^2))).mul
      (tendsto_finset_prod (Finset.range n) (fun j _ => ht j))

theorem thetaPartial_limit {q s : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : |s| = 1) :
    Tendsto (fun M => thetaPartial q M s) atTop
      (𝓝 (1 + 2 * ∑' j : ℕ, s^(j+1) * q^((j+1)^2))) := by
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
  apply tendsto_tsum_of_dominated_convergence (theta_series hq).1
  · intro j
    exact tendsto_const_nhds.mul (thetaWeight_limit hq _)
  · exact Eventually.of_forall fun M j => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, hs, one_pow, one_mul]
      exact thetaWeight_le hq M _

theorem thetaProd_limit {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun M => ∏ j ∈ Finset.range M,
      ((1-q^(2*j+1))/(1+q^(2*j+1)))^2) atTop (𝓝 (thetaRatio q)) := by
  have h₁ : Tendsto (fun M => thetaPartial q M 1) atTop (𝓝 (theta3 q)) := by
    simpa [theta3] using thetaPartial_limit hq (s := 1) (by simp)
  have h₂ : Tendsto (fun M => thetaPartial q M (-1)) atTop (𝓝 (theta4 q)) :=
    thetaPartial_limit hq (by simp)
  exact (h₂.div h₁ (theta_series hq).2.2.ne').congr'
    (Eventually.of_forall fun M => (thetaPartial_ratio hq M).symm)

theorem thetaProduct_proved : thetaProduct := by
  intro q hq
  let h := -2*log q
  have hh : 0 < h := mul_pos_of_neg_of_neg (by norm_num) (log_neg hq.1 hq.2)
  have he : HasProd (fun j : ℕ => ((1-q^(2*j+1))/(1+q^(2*j+1)))^2)
      (U1.ripple h) := by
    rw [U1.ripple_exp hh]
    apply (U1.ripple_product hh).congr_fun
    intro j
    have e : q^(2*j+1) = exp (-(((j:ℝ)+1/2)*h)) := by
      conv_lhs => rw [←exp_log hq.1,←exp_nat_mul]
      push_cast
      unfold h
      ring_nf
    rw [e]; rfl
  rwa [←tendsto_nhds_unique he.tendsto_prod_nat (thetaProd_limit hq)]

end PriceOfLocality.Ell
