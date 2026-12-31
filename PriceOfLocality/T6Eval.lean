import PriceOfLocality.T6Coeff

/-! The same two finite products evaluated by coefficients and by factors. -/
noncomputable section
namespace PriceOfLocality.Ell
open Set Polynomial

def thetaPartial (q : ℝ) (M : ℕ) (s : ℝ) : ℝ :=
  1 + 2 * ∑' j : ℕ, s^(j+1) * thetaWeight q M (j+1)

theorem thetaPoly_centered {q s : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : s^2 = 1)
    (M : ℕ) :
    (thetaPoly q M).eval s =
      (thetaPoly q M).coeff M * s^M * thetaPartial q M s := by
  let f : ℕ → ℝ := fun n => (thetaPoly q M).coeff n * s^n
  let K := (thetaPoly q M).coeff M * s^M
  have hr (j : ℕ) : f (M+1+j) = K * (s^(j+1) * thetaWeight q M (j+1)) := by
    unfold f K
    rw [show M+1+j=M+(j+1) by omega,thetaPoly_right hq M, pow_add]
    ring
  have hl (j : ℕ) (hj : j < M) :
      f (M-1-j) = K * (s^(j+1) * thetaWeight q M (j+1)) := by
    have e : s^(M-(j+1)) = s^(M+(j+1)) := by
      conv_rhs =>
        rw [show M+(j+1)=M-(j+1)+2*(j+1) by omega,pow_add,pow_mul,hs,one_pow,mul_one]
    unfold f K
    rw [show M-1-j=M-(j+1) by omega,thetaPoly_left hq M _ hj,e,pow_add]
    ring
  have ht : ∑' j : ℕ, s^(j+1) * thetaWeight q M (j+1) =
      ∑ j ∈ Finset.range M, s^(j+1) * thetaWeight q M (j+1) := by
    apply tsum_eq_sum
    intro j hj
    rw [Finset.mem_range] at hj
    rw [thetaWeight_of_lt (by omega),mul_zero]
  rw [eval_eq_sum_range' ((thetaPoly_degree q M).trans_lt
    (show 2*M < M+1+M by omega)),thetaPartial,ht]
  change ∑ n ∈ Finset.range (M+1+M), f n = K * _
  rw [Finset.sum_range_add,Finset.sum_range_succ,←Finset.sum_range_reflect f M,
    Finset.sum_congr rfl (fun j hj => hl j (Finset.mem_range.mp hj)),
    Finset.sum_congr rfl (fun j _ => hr j), ←Finset.mul_sum]
  change _ + K + _ = _
  ring

theorem thetaPoly_factors {q s : ℝ} (hs : s^2 = 1) (M : ℕ) :
    (thetaPoly q M).eval s = s^M *
      ∏ j ∈ Finset.range M, (1 + q^(2*j+1) * s)^2 := by
  have e (a : ℝ) : (1+a*s)*(s+a) = s * (1+a*s)^2 := by
    rw [show s+a=s*(1+a*s) by linear_combination -a*hs]
    ring
  rw [thetaPoly,eval_prod]
  simp only [eval_add,eval_mul,eval_one,eval_X,eval_C,e,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_range]

theorem thetaPartial_prod {q s : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : s^2 = 1) (M : ℕ) :
    ∏ j ∈ Finset.range M, (1 + q^(2*j+1) * s)^2 =
    (thetaPoly q M).coeff M * thetaPartial q M s := by
  have h := (thetaPoly_factors (q := q) hs M).symm.trans (thetaPoly_centered hq hs M)
  have hs0 : s ≠ 0 := fun e => by rw [e] at hs; norm_num at hs
  rwa [mul_comm ((thetaPoly q M).coeff M),mul_assoc,mul_right_inj' (pow_ne_zero M hs0)] at h

theorem thetaPartial_ratio {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (M : ℕ) :
    ∏ j ∈ Finset.range M, ((1-q^(2*j+1))/(1+q^(2*j+1)))^2 =
      thetaPartial q M (-1) / thetaPartial q M 1 := by
  have h₁ := thetaPartial_prod hq (s := 1) (by norm_num) M
  have h₂ := thetaPartial_prod hq (s := -1) (by norm_num) M
  simp only [mul_one,mul_neg_one,←sub_eq_add_neg] at h₁ h₂
  have h0 := hq.1
  have hp : 0 < ∏ j ∈ Finset.range M, (1+q^(2*j+1))^2 := Finset.prod_pos fun _ _ => by positivity
  rw [h₁] at hp
  simp only [div_pow,Finset.prod_div_distrib,h₁,h₂]
  exact mul_div_mul_left _ _ (mul_ne_zero_iff.mp hp.ne').1

end PriceOfLocality.Ell
