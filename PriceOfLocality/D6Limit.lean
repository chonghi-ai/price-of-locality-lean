import PriceOfLocality.D6Sandwich
import PriceOfLocality.J6Joint

/-! Theorem 2.3(2). The first inequality encodes the liminf without taking
a real logarithm of zero. Both thresholds are chosen before m and β. -/
noncomputable section
namespace PriceOfLocality.Dim
open Real Joint
variable {D : ℕ} {δ μ A ε : ℝ}

theorem dimension_lower (hd : 0 < δ) (hu : δ < 1/2)
    (hD : 1 ≤ D) (hμ : |μ| < 2*D) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β →
      X ≤ log (β/m) → value D m δ β μ ≤ exp (-((coeff δ-ε)*(log (β/m))^2)) := by
  let e := min (coeff δ) ε / 2
  have hc := coeff_pos hd hu
  have hep : 0 < e := half_pos (lt_min hc he)
  have hec : e < coeff δ := (half_lt_self (lt_min hc he)).trans_le (min_le_left _ _)
  have heε : e < ε := (half_lt_self (lt_min hc he)).trans_le (min_le_right _ _)
  let s : ℝ := min 1 (D - |μ|/2)
  have hs : 0 < s := lt_min zero_lt_one (by linarith)
  obtain ⟨X,H⟩ := lower_rate_v7 hd hu e hep
  obtain ⟨Y,S⟩ := fill_lower_shift (sub_lt_sub_left heε (coeff δ)) (sub_pos.mpr hec) (log s) X
  refine ⟨Y, fun m β hm hb hx => ?_⟩
  obtain ⟨hx',hpow⟩ := S _ hx _ (fill_log_shift hb hm hs).ge
  exact (sandwich_right hD m δ β hμ).trans
    ((H m _ hm (mul_pos hb hs) hx').trans (exp_le_exp.mpr (neg_le_neg hpow)))

theorem dimension_upper (hd : 0 < δ) (hu : δ < 1/2) (hD : 1 ≤ D) (μ : ℝ)
    (hA : 2 * coeff δ < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) →
      exp (-((coeff δ+ε)*(log (β/m))^2)) ≤ value D m δ β μ := by
  let B := (2*coeff δ+A)/2
  have hc := coeff_pos hd hu
  have hB : 2*coeff δ < B := by unfold B; linarith
  have hBA : B < A := by unfold B; linarith
  have hbp : 0 < B := lt_trans (by positivity) hB
  let s : ℝ := D + |μ|/2
  have hs : 1 ≤ s := le_add_of_le_of_nonneg (by exact_mod_cast hD) (by positivity)
  have hp : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨X,H⟩ := upper_rate_v7 hd hu B hB _ (half_pos he)
  obtain ⟨Y,S⟩ := fill_upper_shift (add_lt_add_right (half_lt_self he) (coeff δ))
    (add_pos hc (half_pos he)) hBA hbp (log s)
  refine ⟨max X Y, fun m β hm hb hx ha => ?_⟩
  have hl : log (β/m) ≤ log (β*s/m) := by
    rw [fill_log_shift hb hm hp]
    exact le_add_of_nonneg_right (log_nonneg hs)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  obtain ⟨hdeg,hpow⟩ := S _ h₂ _ hl (fill_log_shift hb hm hp).le
  exact (exp_le_exp.mpr (neg_le_neg hpow)).trans
    ((H m _ hm (mul_pos hb hp) (h₁.trans hl) (hdeg.trans ha)).trans
      (sandwich_left hD m δ β μ))

theorem dimension_limit (hd : 0 < δ) (hu : δ < 1/2)
    (hD : 1 ≤ D) (hμ : |μ| < 2*D) (hA : 2 * coeff δ < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) → 0 < value D m δ β μ ∧
      |log (1/value D m δ β μ)/(log (β/m))^2 - coeff δ| ≤ ε := by
  obtain ⟨X,L⟩ := dimension_lower hd hu hD hμ he
  obtain ⟨Y,U⟩ := dimension_upper hd hu hD μ hA he
  refine ⟨max 1 (max X Y), fun m β hm hb hx ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  exact log_squeeze (zero_lt_one.trans_le h₁) (L m β hm hb (max_le_iff.mp h₂).1)
    (U m β hm hb (max_le_iff.mp h₂).2 ha)

end PriceOfLocality.Dim
