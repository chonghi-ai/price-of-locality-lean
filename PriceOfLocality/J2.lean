import PriceOfLocality.J2Trial

/-! Corollary 2.2. The estimate used at the minimizing range has no
degree restriction. All claims below use the original β > 1 minimum. -/
noncomputable section
namespace PriceOfLocality.J2
open Real Set Filter Topology Asymptotics

variable {δ θ c : ℝ}

theorem ratio_bound (hd : 0 < δ) (hu : δ < 1/2) (hc : 0 < c) (ht : 0 < θ)
    (hl : Joint.LowerRate δ c) (hr : Joint.UpperRate δ c) {b : ℝ} (hb : √(θ/c) < b) :
    ∀ᶠ β : ℝ in atTop, log (β / minRange δ θ β) / √(log β) ≤ b := by
  have hb' := (sqrt_pos.mpr (div_pos ht hc)).trans hb
  have he : 0 < c-θ/b^2 := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ hc).mp ((sqrt_lt' hb').mp hb)
  obtain ⟨X,hX⟩ := hl _ he
  filter_upwards [eventually_gt_atTop (1:ℝ), (log_top hd hu hc ht hr).eventually_ge_atTop X]
    with β hβ hx
  have hβ' := zero_lt_one.trans hβ
  obtain ⟨hm,hv⟩ := (minRange_spec hd hu ht hβ).1
  have h := hv.trans (hX _ _ hm hβ' hx)
  rw [rpow_def_of_pos hβ', exp_le_exp, sub_sub_cancel] at h
  have hk : θ/b^2 * log (β / minRange δ θ β)^2 ≤ θ * log β := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < b^2), mul_assoc] at hk
  have hq := le_of_mul_le_mul_left hk ht
  rw [div_le_iff₀ (sqrt_pos.mpr (log_pos hβ))]
  have hs : log (β / minRange δ θ β)^2 ≤ (b * √(log β))^2 := by
    rw [mul_pow,sq_sqrt (log_pos hβ).le,mul_comm]
    exact hq
  exact le_of_sq_le_sq hs (by positivity)

theorem polynomial_time (hd : 0 < δ) (hu : δ < 1/2) (hc : 0 < c) (ht : 0 < θ)
    (hl : Joint.LowerRate δ c) (hr : Joint.UpperRate δ c) :
    Tendsto (fun β : ℝ => log (β / (minRange δ θ β : ℝ)) / √(log β))
      atTop (𝓝 (√(θ/c))) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨a,hxa,ha⟩ := exists_between (max_lt (sqrt_pos.mpr (div_pos ht hc)) hx)
    obtain ⟨ha0,hxa'⟩ := max_lt_iff.mp hxa
    filter_upwards [eventually_gt_atTop (1:ℝ), trial_compare hd hu hc ht hr ha0 ha,
      (trial_limit ha0).eventually_const_lt hxa'] with β _ hm hβ
    exact hβ.trans_le (div_le_div_of_nonneg_right hm.2 (sqrt_nonneg _))
  · intro x hx
    obtain ⟨b,hb,hbx⟩ := exists_between hx
    filter_upwards [ratio_bound hd hu hc ht hl hr hb] with β hm
    exact hm.trans_lt hbx

/-- Both forms of (2.11), with the very same error term and opposite signs. -/
theorem inverse_gap (hd : 0 < δ) (hu : δ < 1/2) (hc : 0 < c) (ht : 0 < θ)
    (hl : Joint.LowerRate δ c) (hr : Joint.UpperRate δ c) :
    ∃ E : ℝ → ℝ, E =o[atTop] (fun β : ℝ => √(log β)) ∧ ∀ β : ℝ, 1 < β →
      log (β / minRange δ θ β) = √(θ/c*log β) + E β ∧
      (minRange δ θ β : ℝ) = β * exp (-(√(θ/c*log β)) - E β) := by
  let E : ℝ → ℝ := fun β => log (β / minRange δ θ β) - √(θ/c*log β)
  refine ⟨E,?_,?_⟩
  · apply (isLittleO_iff_tendsto' ?_).mpr
    · have h := (polynomial_time hd hu hc ht hl hr).sub_const (√(θ/c))
      rw [sub_self] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ)] with β hb
      have hp := sqrt_pos.mpr (log_pos hb)
      dsimp only [E]
      rw [sqrt_mul (div_pos ht hc).le,sub_div,mul_div_cancel_right₀ _ hp.ne']
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with β hb
      exact fun h => ((sqrt_pos.mpr (log_pos hb)).ne' h).elim
  · intro β hb
    have hb' := zero_lt_one.trans hb
    have hm : 0 < (minRange δ θ β : ℝ) := Nat.cast_pos.mpr (minRange_spec hd hu ht hb).1.1
    constructor
    · unfold E
      ring
    · rw [show -(√(θ/c*log β)) - E β = -log (β / minRange δ θ β) by unfold E; ring,
        exp_neg, exp_log (div_pos hb' hm)]
      field_simp

end PriceOfLocality.J2
