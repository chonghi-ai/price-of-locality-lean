import PriceOfLocality.U3Extrema

/-! The finite gap formula and product lower bound (6.16). -/
noncomputable section
namespace PriceOfLocality.U3

open Polynomial

def gapProduct (s : Multiset ℝ) (b : ℝ) : ℝ :=
  (s.map fun z => 1 / (1+b/z)^2).prod

theorem gamma_zero (s : Multiset ℝ) : gamma s 0 = 2 * (s.map (fun z => z^2)).prod := by
  have h : (s.map (fun z => z^2)).prod = s.prod ^ 2 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, mul_pow]
  rw [h, gamma, plusPoly_eval, minusPoly_eval]
  simp [two_mul]

variable {s : Multiset ℝ} (hs : ∀ z ∈ s, 0 < z)
include hs

theorem gamma_upper {b : ℝ} (hb : 0 ≤ b) :
    gamma s b ≤ 2 * (minusPoly s).eval b ^ 2 := by
  have hd := (products_mono hs hb le_rfl).2.1
  rw [imbalance, sub_nonneg] at hd
  rw [gamma, two_mul]
  exact add_le_add_left hd _

theorem gapProduct_eq {b : ℝ} (hb : 0 ≤ b) :
    gapProduct s b = (s.map (fun z => z^2)).prod / (minusPoly s).eval b ^ 2 := by
  rw [minusPoly_eval, gapProduct]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    have hz := hs.1
    have he : 1 / (1+b/z)^2 = z^2 / (z+b)^2 := by
      have ht : 1+b/z = (z+b)/z := by rw [add_div, div_self hz.ne']
      rw [ht]
      field_simp
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [he, ih hs.2, div_mul_div_comm, mul_pow]

theorem gap_formula {b : ℝ} (hb : 0 ≤ b) :
    gap (qPoly s b) = bandMin (qPoly s b) ∧
    bandMin (qPoly s b) = 2 * (s.map (fun z => z^2)).prod /
      ((minusPoly s).eval b ^ 2 + (minusPoly s).eval (-b) ^ 2) ∧
    0 < gapProduct s b ∧ gapProduct s b ≤ bandMin (qPoly s b) := by
  obtain ⟨h₁, h₂⟩ := qPoly_extrema hs hb
  have hp := gamma_pos hs 0
  have hq := gamma_pos hs b
  have hm := minusPoly_pos hs hb
  rw [gap, h₂, div_one, h₁]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [gamma_zero, minusPoly_neg, gamma, add_comm ((plusPoly s).eval b ^ 2)]
  · rw [gamma_zero] at hp
    rw [gapProduct_eq hs hb]
    exact div_pos (pos_of_mul_pos_right hp (by norm_num)) (sq_pos_of_pos hm)
  · have he : gapProduct s b = gamma s 0 / (2 * (minusPoly s).eval b ^ 2) := by
      rw [gapProduct_eq hs hb, gamma_zero, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [he]
    exact div_le_div_of_nonneg_left hp.le hq (gamma_upper hs hb)

end PriceOfLocality.U3
