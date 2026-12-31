import PriceOfLocality.FLocal

/-! Nontrivial local jumps on every nonempty ring. These are tests of locality
and of the generator, without a stationarity assumption. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Fin.NatCast
variable {N : ℕ}

theorem operator_neg_self {X : Op N} (h : -X = X) : X = 0 := by
  ext b c : 1
  have he := congrArg (fun Y : Op N => Y b c) h
  rw [Matrix.zero_apply]
  exact neg_eq_self.mp he

theorem site_ne_zero (x : Fin N) : site ann x ≠ 0 := by
  intro h
  have e := site_ac ann ann_star_anti x x
  rw [if_pos rfl, h, zero_mul, mul_zero, zero_add] at e
  exact zero_ne_one e

theorem site_not_even (x : Fin N) : par (site ann x) ≠ site ann x := by
  rw [par_site]
  exact fun h => site_ne_zero x (operator_neg_self h)

theorem site_not_scalar (x : Fin N) : ¬ ∃ z : ℂ, site ann x = z • (1 : Op N) := by
  rintro ⟨z,hz⟩
  apply site_not_even x
  rw [hz, par_smul, par_one]

theorem site_dissipates (x : Fin N) :
    adjD (site ann x) (star (site ann x) * site ann x) = -(star (site ann x) * site ann x) ∧
    adjD (site ann x) (star (site ann x) * site ann x) ≠ 0 := by
  let a := site ann x
  let n := star a * a
  have ha : a * a = 0 := operator_neg_self (neg_eq_of_add_eq_zero_right
    (site_aa ann ann_anti x x))
  have hna : n * a = 0 := by rw [show n = star a * a from rfl, mul_assoc, ha, mul_zero]
  have hcar : a * star a + n = 1 := (site_ac ann ann_star_anti x x).trans (if_pos rfl)
  have han : a * n = a := by
    change a * (star a * a) = a
    rw [← mul_assoc, eq_sub_of_add_eq hcar, sub_mul, one_mul, hna, sub_zero]
  have hnn : n * n = n := by
    change star a * a * n = n
    rw [mul_assoc, han]
  have hn : n ≠ 0 := by
    intro h
    rw [h, mul_zero] at han
    exact site_ne_zero x han.symm
  have hd : adjD a n = -n := by
    unfold adjD
    rw [mul_assoc, hna, mul_zero]
    change 0 - (1/2:ℂ) • (n*n + n*n) = -n
    rw [hnn, ← two_smul ℂ, smul_smul, div_mul_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0),
      one_smul, zero_sub]
  exact ⟨hd, hd.symm ▸ neg_ne_zero.mpr hn⟩

variable [NeZero N]

theorem site_local (m : ℕ) (x₀ : Fin N) : site ann x₀ ∈ arcAlg m x₀ := by
  apply Algebra.subset_adjoin
  exact ⟨0,Or.inl (by simp)⟩

theorem mixed_local (m : ℕ) (x₀ : Fin N) :
    (1 : Op N) + site ann x₀ ∈ arcAlg m x₀ ∧
    par (1 + site ann x₀) ≠ 1 + site ann x₀ ∧
    par (1 + site ann x₀) ≠ -(1 + site ann x₀) := by
  refine ⟨(arcAlg m x₀).add_mem (arcAlg m x₀).one_mem (site_local m x₀), ?_, ?_⟩
  · rw [par_add, par_one]
    exact fun h => site_not_even x₀ (add_left_cancel h)
  · rw [par_add, par_one, par_site, neg_add]
    intro h
    exact one_ne_zero (operator_neg_self (add_right_cancel h.symm))

end PriceOfLocality.RingCAR
