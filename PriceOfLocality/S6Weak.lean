import PriceOfLocality.S6Kernel

/-! Elementary separation by logarithmic averaging. Exceptional roots
are removed only for the pointwise logarithmic comparison. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set MeasureTheory U1 Lower Filter

theorem kernel_total {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable kernel volume a b ∧ (∫ x in a..b, kernel x) ≤ π^2/2 := by
  let R := |a|+|b|+1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨hi,ha⟩ := kernel_ray_mass hr
  have h : (fun x => kernel (-x)) = kernel := funext kernel_neg
  have hl := (IntervalIntegrable.iff_comp_neg (f := kernel)).mp hi
  rw [h,neg_zero] at hl
  have hp := hl.symm.trans hi
  have he : (∫ t in -R..0, kernel t) = (∫ t in (0:ℝ)..R, kernel t) := by
    conv_rhs => rw [←h]
    rw [intervalIntegral.integral_comp_neg kernel,neg_zero]
  have h1 : -R ≤ a := by unfold R; linarith [neg_abs_le a,abs_nonneg b]
  have h2 : b ≤ R := by unfold R; linarith [le_abs_self b,abs_nonneg a]
  have hk (t : ℝ) : 0 ≤ kernel t := by
    rcases lt_trichotomy t 0 with ht|ht|ht
    · rw [←kernel_neg]; exact (kernel_pos (neg_pos.mpr ht)).le
    · simp [ht,kernel,node_zero]
    · exact (kernel_pos ht).le
  refine ⟨hp.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith : -R ≤ R)]
                          exact Icc_subset_Icc h1 h2), ?_⟩
  apply le_trans (intervalIntegral.integral_mono_interval h1 hab h2
    (Eventually.of_forall hk) hp)
  rw [← intervalIntegral.integral_add_adjacent_intervals hl.symm hi,he]
  linarith

def attenuation (u : Multiset ℝ) (x : ℝ) :=
  (u.map fun z => 2*kernel (x-log z)).sum

theorem attenuation_cons (u : Multiset ℝ) (z x : ℝ) :
    attenuation (z ::ₘ u) x = 2*kernel (x-log z)+attenuation u x := by
  simp [attenuation]

theorem attenuation_mass (u : Multiset ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (attenuation u) volume a b ∧
    (∫ x in a..b, attenuation u x) ≤ (u.card:ℝ)*π^2 := by
  induction u using Multiset.induction_on with
  | empty => simp [show attenuation 0 = fun _ => 0 by ext; simp [attenuation]]
  | cons z u ih =>
    obtain ⟨hi,hb⟩ := kernel_total (sub_le_sub hab (le_refl (log z)))
    have hf : IntervalIntegrable (fun x => kernel (x-log z)) volume a b := by
      simpa using hi.comp_sub_right (log z)
    rw [show attenuation (z ::ₘ u) = fun x => 2*kernel (x-log z)+attenuation u x
      from funext (attenuation_cons u z)]
    refine ⟨(hf.const_mul 2).add ih.1,?_⟩
    rw [intervalIntegral.integral_add (hf.const_mul 2) ih.1,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih.2]

theorem attenuation_eq (u : Multiset ℝ) (hu : ∀ z ∈ u, 0 < z) :
    ∀ᵐ x : ℝ, 0 < realRatio u (exp x) ∧ attenuation u x = -log (realRatio u (exp x)) := by
  induction u using Multiset.induction_on with
  | empty => simp [realRatio,attenuation]
  | cons z u ih =>
    rw [Multiset.forall_mem_cons] at hu
    filter_upwards [ih hu.2, (volume : Measure ℝ).ae_ne (log z)] with x hx he
    have hp := hu.1
    have he' : node (x-log z) = -((z-exp x)/(z+exp x)) := by
      rw [node, neg_sub, exp_sub, exp_log hp]
      field_simp
      ring
    have hn := node_ne (sub_ne_zero.mpr he)
    have hh : realRatio (z ::ₘ u) (exp x) = (node (x-log z))^2 * realRatio u (exp x) := by
      simp [realRatio,he']
    rw [hh,attenuation_cons,hx.2,kernel,log_mul (pow_ne_zero 2 hn) hx.1.ne',log_pow]
    exact ⟨mul_pos (sq_pos_of_ne_zero hn) hx.1, by push_cast; ring⟩

theorem weak_separation {u : Multiset ℝ} {r v : ℝ}
    (hu : ∀ z ∈ u, 0 < z) (hr : r ∈ Ioo (0:ℝ) 1)
    (hv : ∀ t ∈ Icc r 1, realRatio u t ≤ v) :
    log (1/r) * log (1/v) ≤ (u.card:ℝ) * π^2 := by
  have h := (log_neg hr.1 hr.2).le
  obtain ⟨hi,hm⟩ := attenuation_mass u h
  have he : (fun _ => log (1/v)) ≤ᵐ[volume.restrict (Icc (log r) 0)] attenuation u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (attenuation_eq u hu)] with x hx he
    have hv' := hv (exp x) ⟨(exp_log hr.1).symm.le.trans (exp_le_exp.mpr hx.1),exp_le_one_iff.mpr hx.2⟩
    rw [he.2,one_div,log_inv]
    exact neg_le_neg (log_le_log he.1 hv')
  have hb := (intervalIntegral.integral_mono_ae_restrict h intervalIntegrable_const hi he).trans hm
  rwa [intervalIntegral.integral_const,smul_eq_mul,zero_sub,← log_inv,← one_div] at hb

end PriceOfLocality.Ell
