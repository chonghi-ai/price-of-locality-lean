import PriceOfLocality.LUniformEstimate

/-! Uniformity and passage to the supremum. The last argument of
uniform_reduce is the first inequality of (5.17) at ρ = 1, explicitly
specialized to a normalized feasible pair. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Set Polynomial

variable {μ : ℝ → ℝ} {δ ε κ η : ℝ}

/-- The large-Y and small-Y cases use the same threshold. -/
theorem uniform_pair_threshold (hμ : muLog μ)
    (hd : 0 < δ) (hu : δ < 1/2) (he : 0 < ε)
    (hk : 0 < κ) (hp : (1+κ)*δ < 1/2)
    (hη : 0 < η) (hL : η < cutL δ κ)
    (hc : costCoeff μ δ - ε/2 < cutCost μ δ κ η) :
    ∃ X : ℝ, ∀ (x : ℝ), X ≤ x → ∀ Y Z : ℝ, 0 ≤ Y →
      cutCost μ δ κ η * (thermalLog x Y δ κ η 1)^2 ≤ Y + 1 →
      Y - log 2 ≤ Z →
      (costCoeff μ δ - ε)*x^2 ≤ Z := by
  have hT : 0 ≤ costCoeff μ δ + 1 := by linarith [costCoeff_pos hμ hd hu]
  obtain ⟨X,hX⟩ := uniform_threshold
    (log (cutS δ κ * (6.23*(costCoeff μ δ + 1)+10.35) / η)) he hc
  refine ⟨X,?_⟩
  intro x hx Y Z hy hf hz
  obtain ⟨hx1,hHigh,hLow⟩ := hX x hx
  rcases le_or_gt Y ((costCoeff μ δ + 1)*x^2) with hY | hY
  · have hl := thermalLog_lower (cutS_pos hd hk hp) hη hT hx1 hy hY
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) hl 2)
      (cutCost_pos hμ hd hk.le hp hL).le
    linarith only [hm,hf,hz,hLow]
  · linarith only [hY,hz,hHigh]

theorem bound_gap_of_log {A r : ℝ} (hr : 0 < r) (h : A ≤ log (1/r)) :
    r ≤ exp (-A) := by
  rw [← log_le_iff_le_exp hr]
  rw [log_div one_ne_zero hr.ne', log_one] at h
  linarith

/-- Passage to (2.9) does not require attainment. The inserted zero
makes the estimate meaningful in the empty case too. -/
theorem uniform_reduce (hμ : muLog μ) (hcont : ContinuousOn μ (Ioo 0 1))
    (hd : 0 < δ) (hu : δ < 1/2) (he : 0 < ε)
    (applyFinite : ∀ (κ η : ℝ), 0 < κ → κ ≤ 1 → (1+κ)*δ < 1/2 →
      0 < η → η < cutL δ κ → η < 5 →
      ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β →
      ∀ q o : ℝ[X], PolFeasible m δ β q o → bandMax q = 1 →
      cutCost μ δ κ η * (thermalLog (log (β/m)) (thermalY q) δ κ η 1)^2 ≤ thermalY q + 1) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      circValue m δ β ≤ exp (-((costCoeff μ δ - ε)*(log (β/m))^2)) := by
  obtain ⟨κ,η,hk,hk1,hp,hη,hL,h5,hc⟩ := uniform_choice hcont hd hu he
  obtain ⟨X,hX⟩ := uniform_pair_threshold hμ hd hu he hk hp hη hL hc
  refine ⟨X,?_⟩
  intro m β hm hb hx
  rw [circValue_eq_polValue]
  apply (valueWithZero_spec (S := polValues m δ β) (fun _ h => (polValues_mem h).2)).2
  rintro r (rfl | ⟨q,o,hf,rfl⟩)
  · exact (exp_pos _).le
  · obtain ⟨hg,hn,_,hgq⟩ := hf.normalize
    rw [← hgq]
    exact bound_gap_of_log hg.gap_mem.1
      (hX _ hx _ _ (thermalY_pos hg hn).le
        (applyFinite κ η hk hk1 hp hη hL h5 m β hm hb _ _ hg hn) (thermal_gap hg hn))

end PriceOfLocality.Lower
