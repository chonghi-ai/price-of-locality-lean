import PriceOfLocality.LRootMass

/-! Integrating the original counting function for (5.13). The factors
used to estimate it in (5.12) are allowed to vary with the radius. -/
noncomputable section
namespace PriceOfLocality.Lower
open MeasureTheory Real Set

variable {s : Multiset ℂ} {A C α a R₀ : ℝ}

theorem count_log_integrable (C : ℝ) (hA : 0 < A) (hAR : A ≤ R₀) :
    IntervalIntegrable (fun r : ℝ => 2*C*log (r/A)/r) volume A R₀ := by
  have hr : ∀ x ∈ uIcc A R₀, 0 < x := by
    rw [uIcc_of_le hAR]
    exact fun x hx => hA.trans_le hx.1
  have hl : ContinuousOn (fun x : ℝ => log (x/A)) (uIcc A R₀) :=
    (continuousOn_id.div_const A).log (fun x hx => (div_pos (hr x hx) hA).ne')
  exact ((continuousOn_const.mul hl).div continuousOn_id
    (fun x hx => (hr x hx).ne')).intervalIntegrable

theorem count_log_integral (C : ℝ) (hA : 0 < A) (hAR : A ≤ R₀) :
    (∫ r in A..R₀, 2*C*log (r/A)/r) = C*(log (R₀/A))^2 := by
  have hd : ∀ r ∈ uIcc A R₀,
      HasDerivAt (fun x => C * (log (x/A))^2) (2*C*log (r/A)/r) r := by
    rw [uIcc_of_le hAR]
    intro r hr
    have hr' := hA.trans_le hr.1
    have h := ((((hasDerivAt_id' r).div_const A).log (div_pos hr' hA).ne').pow 2).const_mul C
    convert h using 1
    norm_num
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (count_log_integrable C hA hAR),
    div_self hA.ne', log_one]
  ring

theorem count_to_mass (hs : ∀ z ∈ s, z ≠ 0)
    (hA : 0 < A) (hR : 0 < R₀) (hC : 0 ≤ C)
    (hcnt : ∀ r : ℝ, 0 < r → r ≤ R₀ →
      2*C*max (log (r/A)) 0 ≤ (count s r : ℝ)) :
    C*(max (log (R₀/A)) 0)^2 ≤ mass s R₀ := by
  rw [← count_integral hs hR]
  have nonneg : ∀ r ∈ Icc 0 R₀, 0 ≤ (count s r : ℝ)/r :=
    fun r hr => div_nonneg (Nat.cast_nonneg _) hr.1
  rcases le_or_gt R₀ A with h | h
  · rw [max_eq_right (log_nonpos (div_pos hR hA).le ((div_le_one hA).mpr h)), sq,
      zero_mul, mul_zero]
    exact intervalIntegral.integral_nonneg hR.le nonneg
  · have hi : IntervalIntegrable (fun r => (count s r : ℝ) / r) volume A R₀ := by
      apply (count_integrable hs hR).mono_set
      rw [uIcc_of_le h.le, uIcc_of_le hR.le]
      exact Icc_subset_Icc hA.le le_rfl
    have hn : 0 ≤ ∫ r in (0:ℝ)..A, (count s r : ℝ)/r :=
      intervalIntegral.integral_nonneg hA.le
        (fun r hr => nonneg r ⟨hr.1, hr.2.trans h.le⟩)
    rw [max_eq_left (log_nonneg ((one_le_div hA).mpr h.le)),
      ← count_log_integral C hA h.le,
      ← intervalIntegral.integral_add_adjacent_intervals (count_integrable hs hA) hi]
    apply le_add_of_nonneg_of_le hn
    refine intervalIntegral.integral_mono_on h.le (count_log_integrable C hA h.le) hi ?_
    intro r hr
    have hr' := hA.trans_le hr.1
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity : 0 ≤ 2*C)).trans
        (hcnt r hr' hr.2)) hr'.le

theorem integrate_count {m : ℕ} {Y ρ : ℝ} (hs : ∀ z ∈ s, z ≠ 0)
    (hm : 1 ≤ m) (hr : 0 < ρ) (hα : 0 < α) (ha : 0 < a) (hC : 0 ≤ C)
    (hJ : mass s (ρ / m) ≤ Y + ρ)
    (hcnt : ∀ r : ℝ, 0 < r → r ≤ ρ / m →
      2*C*max (log (α*r/a)) 0 ≤ (count s r : ℝ)) :
    C * (max (log (α*ρ / ((m:ℝ)*a))) 0)^2 ≤ Y + ρ := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he : α*ρ / ((m:ℝ)*a) = ρ / m / (a/α) := by field_simp
  rw [he]
  apply le_trans _ hJ
  refine count_to_mass hs (div_pos ha hα) (div_pos hr hm') hC ?_
  intro r hr' hr''
  rw [show r/(a/α) = α*r/a by field_simp]
  exact hcnt r hr' hr''

end PriceOfLocality.Lower
