import PriceOfLocality.D6Limit

/-! At arbitrary large log scales both choices in Joint.build_at_scale
occur for the temperature on the left of (7.2). Here C = 2A+2. -/
noncomputable section
namespace PriceOfLocality.Dim
open Real Joint

def AtScale (D : ℕ) (δ μ A X x : ℝ) (m : ℕ) : Prop :=
  1 ≤ m ∧ A*x ≤ m ∧ ∃ β : ℝ, 0 < β ∧ log (β*(D+|μ|/2)/m) = x ∧
    X ≤ log (β/m) ∧ A*log (β/m) ≤ m ∧ 0 < value D m δ β μ ∧ value D m δ β μ < 1

theorem both_branches {D : ℕ} {δ μ A : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) (hD : 1 ≤ D) (hμ : |μ| < 2*D)
    (hA : 2 * coeff δ < A) (X : ℝ) :
    ∃ x : ℝ, X ≤ x ∧
      (∃ m : ℕ, AtScale D δ μ A X x m ∧ (m:ℝ) ≤ (2*A+2)*x) ∧
      (∃ m : ℕ, AtScale D δ μ A X x m ∧ (2*A+2)*x < m) := by
  have hc := coeff_pos hd hu
  have hp := (show 0 < 2*coeff δ by positivity).trans hA
  let s : ℝ := D+|μ|/2
  have hs : 1 ≤ s := le_add_of_le_of_nonneg (by exact_mod_cast hD) (by positivity)
  have hs' := zero_lt_one.trans_le hs
  obtain ⟨Y,H⟩ := sample_region_v7 hd hu hA
  obtain ⟨Z,L⟩ := dimension_lower hd hu hD hμ (half_pos hc)
  let x := max (max Y 1) (max (max X Z) 1 + log s)
  have h₁ : Y ≤ x ∧ 1 ≤ x := max_le_iff.mp (le_max_left _ _)
  have h₂ : max (max X Z) 1 + log s ≤ x := le_max_right _ _
  have h₃ : max (max X Z) 1 ≤ x := (le_add_of_nonneg_right (log_nonneg hs)).trans h₂
  have hx : 0 < x := zero_lt_one.trans_le h₁.2
  have hall (m : ℕ) (ham : A*x ≤ m) : AtScale D δ μ A X x m := by
    have hm : 0 < (m:ℝ) := (mul_pos hp hx).trans_le ham
    have hm' : 1 ≤ m := Nat.cast_pos.mp hm
    let β := m*exp x/s
    have hb : 0 < β := div_pos (mul_pos hm (exp_pos _)) hs'
    obtain ⟨hl,hp',_⟩ := H x m h₁.1 hm' ham
    have hβ : β*s = m*exp x := div_mul_cancel₀ _ hs'.ne'
    have hy : log (β/m)+log s = x := by rw [← fill_log_shift hb hm' hs',hβ,hl]
    have hz : max (max X Z) 1 ≤ log (β/m) := by linarith only [hy,h₂]
    have hy' : log (β/m) ≤ x := by linarith only [hy,log_nonneg hs]
    refine ⟨hm',ham,β,hb,?_,(max_le_iff.mp (max_le_iff.mp hz).1).1,
      (mul_le_mul_of_nonneg_left hy' hp.le).trans ham,?_,?_⟩
    · rw [show (m:ℝ)*exp x/s * (D + |μ| / 2) = m*exp x from hβ]
      exact hl
    · apply lt_of_lt_of_le _ (sandwich_left hD m δ β μ)
      change 0 < circValue m δ (β*s)
      rwa [hβ]
    · apply (L m β hm' hb (max_le_iff.mp (max_le_iff.mp hz).1).2).trans_lt
      apply exp_lt_one_iff.mpr
      have ht : 0 < log (β/m) := zero_lt_one.trans_le (max_le_iff.mp hz).2
      exact neg_neg_of_pos (mul_pos (by linarith) (by positivity))
  refine ⟨x,(max_le_iff.mp (max_le_iff.mp h₃).1).1,⟨⌈A*x⌉₊,hall _ (Nat.le_ceil _),?_⟩,?_⟩
  · have ht := Nat.ceil_lt_add_one (mul_pos hp hx).le
    linarith only [ht,h₁.2,mul_pos hp hx]
  · obtain ⟨m,hm⟩ := exists_nat_gt ((2*A+2)*x)
    exact ⟨m,hall m (by linarith only [hm,hx,mul_pos hp hx]),hm⟩

end PriceOfLocality.Dim
