import PriceOfLocality.Batch02
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.FieldSimp

/-! Occupation symbol in (2.2) and the pointwise inequalities of Theorem 4.3. -/
noncomputable section
namespace PriceOfLocality

def thermal (β x : ℝ) : ℝ := 1 / (1 + Real.exp (2 * β * Real.cos x))

theorem thermal_eq (β x : ℝ) :
    thermal β x = 1 / 2 - target β (Real.cos x) := by
  rw [thermal, target, Real.tanh_eq, Real.exp_neg,
    show 2 * β * Real.cos x = β * Real.cos x + β * Real.cos x by ring, Real.exp_add]
  have he := Real.exp_pos (β * Real.cos x)
  field_simp
  ring

theorem thermal_neg (β x : ℝ) : thermal β (-x) = thermal β x := by
  rw [thermal, thermal, Real.cos_neg]

theorem thermal_shift (β x : ℝ) :
    thermal β (x + Real.pi) = 1 - thermal β x := by
  rw [thermal_eq, Real.cos_add_pi, thermal_eq, target, target, mul_neg, Real.tanh_neg]
  ring

/-- The two rates at a single angle with floor r and target n. -/
def slice (δ r n a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ r ≤ a+b ∧ a+b ≤ 1 ∧ |a - n * (a+b)| ≤ δ * (a+b)

theorem slice_mean {δ r n a b c d : ℝ} (h : slice δ r n a b) (k : slice δ r n c d) :
    slice δ r n ((a+c)/2) ((b+d)/2) := by
  obtain ⟨ha,hb,hl,hu,he⟩ := h
  obtain ⟨hc,hd,hk,hv,hf⟩ := k
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  obtain ⟨h₃,h₄⟩ := abs_le.mp hf
  exact ⟨by linarith, by linarith, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Normalize by a positive maximum. Neither the target nor δ is rescaled. -/
theorem slice_normalize {δ n a b L M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a+b) (hM : 0 < M) (hl : L ≤ a+b) (hu : a+b ≤ M)
    (he : |a/(a+b)-n| ≤ δ) :
    slice δ (L / M) n (M⁻¹*a) (M⁻¹*b) := by
  have he' := (residual_iff hp).2 he
  have hi := inv_pos.mpr hM
  refine ⟨mul_nonneg hi.le ha, mul_nonneg hi.le hb, ?_, ?_, ?_⟩
  · rw [← mul_add, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hl hM.le
  · rw [← mul_add, ← div_eq_inv_mul]
    exact (div_le_one hM).mpr hu
  · rw [show M⁻¹*a - n * (M⁻¹*a+M⁻¹*b) = M⁻¹*(a-n*(a+b)) by ring,
      abs_mul, abs_of_pos hi, show δ * (M⁻¹*a+M⁻¹*b) = M⁻¹*(δ*(a+b)) by ring]
    exact mul_le_mul_of_nonneg_left he' hi.le

end PriceOfLocality
