import PriceOfLocality.S6Landen

/-! A bounded logarithmic remainder, uniform on the whole modulus interval. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set MeasureTheory

variable {s : ℝ}

theorem sec2_integral {b : ℝ} (hb : 0 ≤ b) (hd : b < π/2) :
    (∫ t in (0:ℝ)..b, 1/cos t^2) = tan b := by
  have hc (t : ℝ) (ht : t ∈ uIcc 0 b) : cos t ≠ 0 := by
    rw [uIcc_of_le hb] at ht
    exact (cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos], ht.2.trans_lt hd⟩).ne'
  have hf : ContinuousOn (fun t => 1/cos t^2) (uIcc 0 b) :=
    continuousOn_const.div (by fun_prop) fun t ht => pow_ne_zero 2 (hc t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_tan (hc t ht)) (hf.intervalIntegrable),tan_zero,sub_zero]

theorem quarter_cos {t : ℝ} (ht : t ∈ Icc (0:ℝ) (π/4)) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩

theorem quarter_estimate (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..π/4, integrand (compMod s) t) ≤ 1 := by
  have hb : 0 ≤ π/4 := by positivity
  have hf : ContinuousOn (fun t => 1/cos t^2) (uIcc 0 (π/4)) := by
    rw [uIcc_of_le hb]
    exact continuousOn_const.div (by fun_prop) fun _ ht => pow_ne_zero 2 (quarter_cos ht).ne'
  calc
    _ ≤ ∫ t in (0:ℝ)..π/4, 1/cos t^2 := by
      apply intervalIntegral.integral_mono_on hb
        ((integrand_cont (compMod_mem hs)).intervalIntegrable _ _) hf.intervalIntegrable
      intro t ht
      have hc := quarter_cos ht
      apply one_div_le_one_div_of_le (by positivity : 0 < cos t^2)
      refine (show cos t^2 ≤ cos t by nlinarith [cos_le_one t]).trans ?_
      apply (le_sqrt hc.le (Real.sqrt_pos.mp (root_pos (compMod_mem hs) t)).le).mpr
      rw [compMod_sq hs, cos_sq']
      nlinarith [sq_nonneg (s*sin t)]
    _ = _ := by rw [sec2_integral hb (by linarith [pi_pos]),tan_pi_div_four]

theorem reverse_short (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t in (0:ℝ)..arctan s, integrand (compMod s) (π/2-t)) ≤ 1 := by
  have hb := arctan_nonneg.mpr hs.1.le
  have h := hs.1
  have hc : Continuous (fun t => integrand (compMod s) (π/2-t)) :=
    (integrand_cont (compMod_mem hs)).comp (continuous_const.sub continuous_id)
  calc
    _ ≤ ∫ _ in (0:ℝ)..arctan s, 1/s := by
      apply intervalIntegral.integral_mono_on hb (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro t _
      apply one_div_le_one_div_of_le h
      change s ≤ √(1 - (compMod s)^2 * sin (π/2-t)^2)
      exact (compMod_twice hs).symm.le.trans
        (sqrt_le_sqrt (radicand_lower _ _))
    _ ≤ _ := by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one_div,div_le_one h]
      have hm := (arctan_mono hs.2.le).trans arctan_one.le
      have hp : ContinuousOn (fun t => 1/cos t^2) (uIcc 0 (arctan s)) := by
        rw [uIcc_of_le hb]
        exact continuousOn_const.div (by fun_prop) fun _ ht =>
          pow_ne_zero 2 (quarter_cos ⟨ht.1, ht.2.trans hm⟩).ne'
      have hl : (∫ _ in (0:ℝ)..arctan s, (1:ℝ)) ≤ ∫ t in (0:ℝ)..arctan s, 1/cos t^2 := by
        apply intervalIntegral.integral_mono_on hb (continuous_const.intervalIntegrable _ _)
          hp.intervalIntegrable
        intro t ht
        have ht0 := quarter_cos ⟨ht.1, ht.2.trans hm⟩
        rw [le_div_iff₀ (by positivity : 0 < cos t^2),one_mul]
        linarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)]
      rwa [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,
        sec2_integral hb (arctan_lt_pi_div_two s),tan_arctan] at hl

theorem reverse_middle (hs : s ∈ Ioo (0:ℝ) 1) :
    (∫ t in arctan s..π/4, integrand (compMod s) (π/2-t)) ≤ log (1/s) := by
  have hb := (arctan_mono hs.2.le).trans arctan_one.le
  have ha := arctan_pos.mpr hs.1
  have hp (t : ℝ) (ht : t ∈ uIcc (arctan s) (π/4)) : 0 < sin t ∧ 0 < cos t := by
    rw [uIcc_of_le hb] at ht
    exact ⟨sin_pos_of_pos_of_lt_pi (ha.trans_le ht.1) (by linarith [ht.2,pi_pos]),
      quarter_cos ⟨ha.le.trans ht.1,ht.2⟩⟩
  have hc : Continuous (fun t => integrand (compMod s) (π/2-t)) :=
    (integrand_cont (compMod_mem hs)).comp (continuous_const.sub continuous_id)
  have hf : ContinuousOn (fun t => 1/(sin t*cos t)) (uIcc (arctan s) (π/4)) :=
    continuousOn_const.div (by fun_prop) fun t ht => (mul_pos (hp t ht).1 (hp t ht).2).ne'
  have hd : ∀ t ∈ uIcc (arctan s) (π/4), HasDerivAt
      (fun x => log (tan x)) (1/(sin t*cos t)) t := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := hp t ht
    have hne : tan t ≠ 0 := by rw [tan_eq_sin_div_cos]; positivity
    convert (hasDerivAt_tan h₂.ne').log hne using 1
    rw [tan_eq_sin_div_cos]
    field_simp
  calc
    _ ≤ ∫ t in arctan s..π/4, 1/(sin t*cos t) := by
      apply intervalIntegral.integral_mono_on hb (hc.intervalIntegrable _ _) hf.intervalIntegrable
      intro t ht
      obtain ⟨h₁,h₂⟩ := hp t (by rwa [uIcc_of_le hb])
      apply one_div_le_one_div_of_le (mul_pos h₁ h₂)
      apply (mul_le_of_le_one_right h₁.le (cos_le_one t)).trans
      apply (le_sqrt h₁.le (Real.sqrt_pos.mp (root_pos (compMod_mem hs) (π/2-t))).le).mpr
      rw [compMod_sq hs,sin_pi_div_two_sub]
      nlinarith [sin_sq_add_cos_sq t,sq_nonneg (s*cos t)]
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hf.intervalIntegrable,
        tan_arctan,tan_pi_div_four, one_div, log_inv,log_one,zero_sub]

theorem mu_upper (hs : s ∈ Ioo (0:ℝ) 1) : mu s ≤ log (1/s)+2 := by
  have hc : Continuous (fun t => integrand (compMod s) (π/2-t)) :=
    (integrand_cont (compMod_mem hs)).comp (continuous_const.sub continuous_id)
  have h := add_le_add (reverse_short hs) (reverse_middle hs)
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_left,
     show π/2-π/4 = π/4 by ring, sub_zero] at h
  have hi := integrand_cont (compMod_mem hs)
  have hq := add_le_add (quarter_estimate hs) h
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)] at hq
  calc
    mu s ≤ K (compMod s) := by
      rw [mu,div_le_iff₀ (mul_pos two_pos (K_pos hs)),mul_comm π]
      exact mul_le_mul_of_nonneg_left (by linarith [K_ge_half hs]) (K_pos (compMod_mem hs)).le
    _ ≤ _ := by unfold K; linarith

end PriceOfLocality.Ell
