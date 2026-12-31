import PriceOfLocality.LBase

/-! The inverse cube tail in Lemma 5.3. Use the reciprocal variable so the
integration interval is compact. The count is strict at every endpoint. -/
noncomputable section
namespace PriceOfLocality.Lower

open Set MeasureTheory intervalIntegral

def cubeTail (s : Multiset ℂ) : ℝ := (s.map fun z => (‖z‖⁻¹)^3).sum

def cubeDensity (s : Multiset ℂ) (x : ℝ) : ℝ := 3*x^2*(count s x⁻¹:ℝ)

theorem cubeDensity_cons {z : ℂ} (hz : 0 < ‖z‖) (s : Multiset ℂ) :
    ∀ x : ℝ, 0 < x → cubeDensity (z ::ₘ s) x =
       (Iio ‖z‖⁻¹).indicator (fun t : ℝ => 3*t^2) x + cubeDensity s x := by
  intro x hx
  by_cases ht : ‖z‖ < x⁻¹
  · have hi : x ∈ Iio ‖z‖⁻¹ := (lt_inv_comm₀ hx hz).mpr ht
    rw [indicator_of_mem hi]
    simp only [cubeDensity, count, near, Multiset.filter_cons_of_pos (p := fun w : ℂ => ‖w‖ < x⁻¹) s ht,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring
  · have hi : x ∉ Iio ‖z‖⁻¹ := fun h => ht ((lt_inv_comm₀ hx hz).mp h)
    rw [indicator_of_notMem hi]
    simp only [cubeDensity, count, near, Multiset.filter_cons_of_neg (p := fun w : ℂ => ‖w‖ < x⁻¹) s ht, zero_add]

theorem cubeDensity_integral {R : ℝ} (hR : 0 < R) {s : Multiset ℂ} (hs : ∀ z ∈ s, R ≤ ‖z‖) :
    IntervalIntegrable (cubeDensity s) volume 0 R⁻¹ ∧
    (∫ x in (0:ℝ)..R⁻¹, cubeDensity s x) = cubeTail s := by
  induction s using Multiset.induction_on with
  | empty =>
    have he : cubeDensity 0 = fun _ => 0 := by funext x; simp [cubeDensity, count, near]
    rw [he]
    exact ⟨intervalIntegral.intervalIntegrable_const, by simp [cubeTail]⟩
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    obtain ⟨hsint, hes⟩ := ih hs.2
    have hz := hR.trans_le hs.1
    have hi : 0 ≤ R⁻¹ := (inv_pos.mpr hR).le
    have hm : ‖z‖⁻¹ ∈ Icc (0:ℝ) R⁻¹ :=
      ⟨(inv_pos.mpr hz).le, (inv_le_inv₀ hz hR).mpr hs.1⟩
    let f := fun t : ℝ => 3*t^2
    let u := (Iio ‖z‖⁻¹).indicator f
    have hf : Continuous f := continuous_const.mul (continuous_id'.pow 2)
    have hu : IntervalIntegrable u volume 0 R⁻¹ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hi]
      exact (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Iio
    have he : (∫ x in (0:ℝ)..R⁻¹, u x) = (‖z‖⁻¹)^3 := by
      have ha : u =ᵐ[volume] (Iic ‖z‖⁻¹).indicator f :=
        indicator_ae_eq_of_ae_eq_set Iio_ae_eq_Iic
      calc
        _ = ∫ x in (0:ℝ)..R⁻¹, (Iic ‖z‖⁻¹).indicator f x :=
          integral_congr_ae (ha.mono fun _ e _ => e)
        _ = ∫ x in (0:ℝ)..‖z‖⁻¹, f x := intervalIntegral.integral_indicator hm
        _ = _ := by
          unfold f
          rw [intervalIntegral.integral_const_mul, integral_pow]
          norm_num
          ring
    have heq : EqOn (fun x => u x + cubeDensity s x) (cubeDensity (z ::ₘ s)) (uIoc 0 R⁻¹) := by
      rw [uIoc_of_le hi]
      exact fun x hx => (cubeDensity_cons hz s x hx.1).symm
    refine ⟨IntervalIntegrable.congr heq (hu.add hsint), ?_⟩
    calc
      _ = ∫ x in (0:ℝ)..R⁻¹, u x + cubeDensity s x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x hx => (heq hx).symm)
      _ = _ := by
        rw [intervalIntegral.integral_add hu hsint, he, hes]
        simp [cubeTail]

theorem far_cube_bound {s : Multiset ℂ} {m : ℕ} {Y R : ℝ}
    (hcount : ∀ u : ℝ, 0 < u → (count s u : ℝ) ≤ Y + Real.exp 1*m*u) (hR : 0 < R) :
    cubeTail (far s R) ≤ Y/R^3 + 3*Real.exp 1*m/(2*R^2) := by
  have hs : ∀ z ∈ far s R, R ≤ ‖z‖ := fun _ hz => (Multiset.mem_filter.mp hz).2
  obtain ⟨hi, he⟩ := cubeDensity_integral hR hs
  have hA : IntervalIntegrable (fun x : ℝ => (3*Y)*x^2) volume 0 R⁻¹ :=
    (continuous_const.mul (continuous_id'.pow 2)).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun x : ℝ => (3*Real.exp 1*m)*x) volume 0 R⁻¹ :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  rw [← he]
  apply le_trans (intervalIntegral.integral_mono_on_of_le_Ioo (inv_pos.mpr hR).le hi (hA.add hB) _)
  · rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
    norm_num
    apply le_of_eq
    ring
  · intro x hx
    have hx' : 0 < x := hx.1
    have hfar : count (far s R) x⁻¹ ≤ count s x⁻¹ :=
      Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.filter_le _ _))
    have hle : (count (far s R) x⁻¹ : ℝ) ≤ Y + Real.exp 1*m*x⁻¹ :=
      le_trans (by exact_mod_cast hfar) (hcount _ (inv_pos.mpr hx'))
    apply le_trans (mul_le_mul_of_nonneg_left hle (show 0 ≤ 3*x^2 by positivity))
    apply le_of_eq
    field_simp

end PriceOfLocality.Lower
