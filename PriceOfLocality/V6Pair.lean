import PriceOfLocality.V6Affine

/-! Reverse interpolation. Start with loss half-endpoints −φ and ψ.
The gain interpolant has two strictly positive half-endpoints, including
when the loss vanishes at −1. -/
noncomputable section
namespace PriceOfLocality.Five
open Real

theorem balance_iff (β t u v : ℝ) : u = exp (2*β*t)*v ↔ g β t*u = v := by
  rw [g,neg_mul,neg_mul,exp_neg,← div_eq_inv_mul,div_eq_iff (exp_pos _).ne',mul_comm v]

theorem affine_sufficient {β : ℝ} (hb : 0 < β) (hφ : phi β ≤ 0) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
      ∀ t, Node t → ramp (-phi β) (psi β) t = exp (2*β*t) * ramp u v t := by
  let L := ramp (-phi β) (psi β)
  let v := g β 1 * psi β
  let u := (g β tm * L tm - v * (1+tm))/(1-tm)
  have hd : dd (fun t => g β t * L t) = 0 := by
    unfold L
    rw [dd_times_ramp]
    ring
  have hm : g β tm * L tm = ramp u v tm := by
    unfold ramp u
    rw [div_mul_cancel₀ _ (sub_pos.mpr tm_upper).ne']
    ring
  have h1 : g β 1 * L 1 = ramp u v 1 := by
    unfold L v
    rw [(ramp_ends _ _).2,(ramp_ends _ _).2]
    ring
  have hv : 0 < v := mul_pos (exp_pos _) (psi_pos hb)
  have hu : 0 < u := by
    apply div_pos _ (sub_pos.mpr tm_upper)
    have hx := mul_pos (mul_pos (sub_pos.mpr (g_strict hb tm_upper)) (psi_pos hb))
      (show 0 < 1+tm by linarith [tm_lower])
    have hy := mul_nonneg (mul_nonneg (show 0 ≤ g β tm from (exp_pos _).le)
      (neg_nonneg.mpr hφ)) (sub_pos.mpr tm_upper).le
    unfold L ramp v
    linarith only [hx,hy]
  exact ⟨u,v,hu,hv,fun t ht => (balance_iff _ _ _ _).mpr (dd_interpolation hd hm h1 t ht)⟩

theorem threshold_pair :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ramp (-phi beta5) (psi beta5) (-1) = 0 ∧
      (∀ t ∈ band, 0 < ramp u v t) ∧
      ∀ t, Node t → ramp (-phi beta5) (psi beta5) t = exp (2*beta5*t) * ramp u v t := by
  obtain ⟨u,v,hu,hv,h⟩ := affine_sufficient beta5_pos phi_zero.le
  exact ⟨u,v,hu,hv,by rw [(ramp_ends _ _).1,phi_zero,neg_zero,mul_zero],
    fun _ ht => ramp_positive hu hv ht,h⟩

end PriceOfLocality.Five
