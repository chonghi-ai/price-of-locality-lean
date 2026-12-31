import PriceOfLocality.D6Sandwich

/-! Concrete checks for the empty transverse tuple, a displaced band,
and the same nonconstant polynomial below two different degree budgets. -/
noncomputable section
namespace PriceOfLocality.Dim
open Polynomial

theorem center_one (m : ℕ) (δ β : ℝ) : value 1 m δ β 0 = circValue m δ β := by
  have hs := dimension_sandwich (D:=1) (μ:=0) le_rfl (by norm_num) m δ β
  norm_num at hs
  exact le_antisymm hs.2 hs.1

theorem shifted_sandwich (m : ℕ) (δ β : ℝ) :
    circValue m δ (β*(7/2)) ≤ value 2 m δ β 3 ∧
    value 2 m δ β 3 ≤ circValue m δ (β*(1/2)) := by
  have hs := dimension_sandwich (D:=2) (μ:=3) (by decide) (by norm_num) m δ β
  norm_num at hs ⊢
  exact hs

theorem shifted_positive : 1/2 ≤ value 2 2 (1/4) (2/7) 3 := by
  have hl := (shifted_sandwich 2 (1/4) (2/7)).1
  norm_num at hl
  rw [circValue_eq_polValue] at hl
  exact witness_at_half.2.2.2.1.trans hl

theorem shifted_empty : value 2 1 (1/10) 8 3 = 0 ∧
    ¬∃ u v : Pt 2 → ℝ, Feasible 1 (1/10) 8 3 u v := by
  have hu := (shifted_sandwich 1 (1/10) 8).2
  norm_num at hu
  rw [empty_circle.2] at hu
  have hz := le_antisymm hu (value_mem _ _ _ _ _).1
  exact ⟨hz,(value_zero_iff _ _ _ _ _).mp hz⟩

theorem two_budgets :
    LukEven 1 (1+X) ∧ LukOdd 1 (1+X) ∧
      Rate 2 10 (fun x : Pt 2 => 1 + scaled 3 x) ∧
      Rate 3 6 (fun x : Pt 2 => 1 + scaled 3 x) := by
  have hn : ∀ x ∈ band, 0 ≤ (1+X : ℝ[X]).eval x := by
    intro x hx
    rw [eval_add,eval_one,eval_X]
    linarith [hx.1]
  have he := luk_even_iff.mp (lukacs (oneAddX_deg.trans (by decide : 1 ≤ 2*1)) hn)
  have ho := luk_odd_iff.mp (lukacs (oneAddX_deg.trans (by decide : 1 ≤ 2*1+1)) hn)
  refine ⟨he,ho,?_,?_⟩
  · simpa using he.rate (D:=2) (by decide) 3 (s:=1) (by norm_num)
  · simpa using ho.rate (D:=2) (by decide) 3 (s:=1) (by norm_num)

end PriceOfLocality.Dim
