import PriceOfLocality.LFarTail
import PriceOfLocality.LFarTaylor

/-! Lemma 5.3, (5.6). Sum the linear terms before taking absolute values. -/
noncomputable section
namespace PriceOfLocality.Lower

theorem far_log_product {s : Multiset ℂ} {t τ R : ℝ} (hR : 0 < R)
    (hs : ∀ z ∈ s, R ≤ ‖z‖) (hτ : τ ≤ R/2) (ht : |t| ≤ τ) :
    factors s t ≠ 0 ∧ factors s (-(t : ℂ)) ≠ 0 ∧
    |Real.log ‖factors s t‖ - Real.log ‖factors s (-(t : ℂ))‖ +
      2*t*((s.map fun z => z⁻¹).sum).re| ≤ (8/9)*τ^3*cubeTail s := by
  induction s using Multiset.induction_on with
  | empty => simp [factors, cubeTail]
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    obtain ⟨hp, hm, herr⟩ := ih hs.2
    have hz := hR.trans_le hs.1
    have hw : ‖(t:ℂ)/z‖ ≤ 1/2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hz]
      linarith only [hτ, ht, hs.1]
    obtain ⟨ha, hb⟩ := far_pair_nonzero hw
    have h₁ : factors (z ::ₘ s) t = (1 - (t:ℂ)/z) * factors s t := by
      simp only [factors, Multiset.map_cons, Multiset.prod_cons]
    have h₂ : factors (z ::ₘ s) (-(t:ℂ)) = (1 + (t:ℂ)/z) * factors s (-(t:ℂ)) := by
      simp only [factors, Multiset.map_cons, Multiset.prod_cons, neg_div, sub_neg_eq_add]
    have herr' : |Real.log ‖1-(t:ℂ)/z‖ - Real.log ‖1+(t:ℂ)/z‖ +
        2*t*(z⁻¹).re| ≤ (8/9)*τ^3*(‖z‖⁻¹)^3 := by
      have h := far_log_cubic hw
      have hr : ((t:ℂ)/z).re = t*(z⁻¹).re := by
        rw [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hr, ← mul_assoc, norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv |t| ‖z‖, mul_pow,
        ← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 3) (by norm_num))
        (by positivity))
    rw [h₁, h₂, norm_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hp),
      Real.log_mul (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr hm),
      Multiset.map_cons, Multiset.sum_cons, Complex.add_re,
      show cubeTail (z ::ₘ s) = (‖z‖⁻¹)^3 + cubeTail s by simp [cubeTail], mul_add ((8/9)*τ^3)]
    refine ⟨mul_ne_zero ha hp, mul_ne_zero hb hm, ?_⟩
    refine le_trans ?_ (add_le_add herr' herr)
    convert abs_add_le (Real.log ‖1-(t:ℂ)/z‖ - Real.log ‖1+(t:ℂ)/z‖ + 2*t*(z⁻¹).re)
      (Real.log ‖factors s t‖ - Real.log ‖factors s (-(t : ℂ))‖ +
        2*t*((s.map fun z => z⁻¹).sum).re) using 2
    ring

theorem far_estimate {s : Multiset ℂ} {m : ℕ} {Y R τ t : ℝ}
    (hcount : ∀ u : ℝ, 0 < u → (count s u : ℝ) ≤ Y + Real.exp 1*m*u)
    (hR : 0 < R) (hτ : τ ≤ R/2) (ht : |t| ≤ τ) :
    |Real.log (‖factors (far s R) t‖ / ‖factors (far s R) (-(t:ℂ))‖)| ≤
      2*τ*‖((far s R).map (fun z => z⁻¹)).sum‖ +
        (8/9)*τ^3*(Y/R^3 + 3*Real.exp 1*m/(2*R^2)) := by
  have hs : ∀ z ∈ far s R, R ≤ ‖z‖ := fun _ hz => (Multiset.mem_filter.mp hz).2
  obtain ⟨hp, hm, herr⟩ := far_log_product hR hs hτ ht
  have hτ₀ := (abs_nonneg _).trans ht
  have htail := far_cube_bound hcount hR
  let z := ((far s R).map (fun z => z⁻¹)).sum
  have hlin : |-(2*t*z.re)| ≤ 2*τ*‖z‖ := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) (Complex.abs_re_le_norm _)
      (abs_nonneg _) (by positivity)
  rw [Real.log_div (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr hm)]
  let q := Real.log ‖factors (far s R) t‖ - Real.log ‖factors (far s R) (-(t:ℂ))‖
  calc
    _ = |-(2*t*z.re) + (q + 2*t*z.re)| := by rw [add_comm q, neg_add_cancel_left]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hlin
      (herr.trans (mul_le_mul_of_nonneg_left htail (by positivity))))

end PriceOfLocality.Lower
