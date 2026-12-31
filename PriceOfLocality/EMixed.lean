import PriceOfLocality.FLocal

/-! Explicit cancellation of mixed-parity terms for even tests.
The main proof implements the same cancellation inside the twisted derivative. -/
noncomputable section
namespace PriceOfLocality.RingCAR
variable {N : ℕ}

def cross (A B X : Op N) : Op N :=
  star A * X * B - (1/2:ℂ) • (star A * B * X + X * (star A * B))

theorem ev_odd (n : Fin N → ℝ) {X : Op N} (h : par X = -X) : ev (density n) X = 0 := by
  have e := ev_par n X
  rw [h] at e
  exact neg_eq_self.mp (by simpa [ev] using e)

theorem par_cross (A B X : Op N) : par (cross A B X) = cross (par A) (par B) (par X) := by
  simp only [cross,par_sub,par_mul,par_star,par_smul,par_add]

theorem adjD_split (A B X : Op N) :
    adjD (A+B) X = adjD A X + adjD B X + cross A B X + cross B A X := by
  simp only [adjD,cross,star_add,add_mul,mul_add,smul_add]
  abel

theorem mixed_cancel (n : Fin N → ℝ) {A B X : Op N}
    (ha : par A = A) (hb : par B = -B) (hx : par X = X) :
    ev (density n) (cross A B X) = 0 ∧ ev (density n) (cross B A X) = 0 ∧
    ev (density n) (adjD (A+B) X) = ev (density n) (adjD A X) + ev (density n) (adjD B X) := by
  have h₁ : ev (density n) (cross A B X) = 0 := by
    apply ev_odd
    rw [par_cross,ha,hb,hx]
    simp only [cross, mul_neg,neg_mul, ← neg_add,smul_neg,neg_sub_neg,neg_sub]
  have h₂ : ev (density n) (cross B A X) = 0 := by
    apply ev_odd
    rw [par_cross,ha,hb,hx]
    simp only [cross,star_neg, mul_neg,neg_mul, ← neg_add,smul_neg,neg_sub_neg,neg_sub]
  refine ⟨h₁,h₂,?_⟩
  rw [adjD_split,ev_add,ev_add,ev_add,h₁,h₂,add_zero,add_zero]

theorem split_arc [NeZero N] {m : ℕ} {x₀ : Fin N} {L : Op N} (hl : L ∈ arcAlg m x₀)
    (n : Fin N → ℝ) :
    ∃ A B : Op N, L = A+B ∧ A ∈ arcAlg m x₀ ∧ B ∈ arcAlg m x₀ ∧
      par A = A ∧ par B = -B ∧ ∀ i : Fin N,
        ev (density n) (adjD L (star (ann i) * ann i)) =
          ev (density n) (adjD A (star (ann i) * ann i)) +
          ev (density n) (adjD B (star (ann i) * ann i)) := by
  let A := (1/2:ℂ) • (L + par L)
  let B := (1/2:ℂ) • (L - par L)
  have ha : par A = A := by unfold A; rw [par_smul,par_add,par_par,add_comm]
  have hb : par B = -B := by unfold B; rw [par_smul,par_sub,par_par,← neg_sub L,smul_neg]
  have e : L = A + B := by
    unfold A B
    rw [← smul_add,show L + par L + (L - par L) = L + L by abel,← two_smul ℂ,smul_smul,
      div_mul_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0),one_smul]
  refine ⟨A,B,e,(arcAlg m x₀).smul_mem ((arcAlg m x₀).add_mem hl (par_mem_arc hl)) _,
    (arcAlg m x₀).smul_mem ((arcAlg m x₀).sub_mem hl (par_mem_arc hl)) _,ha,hb,?_⟩
  intro i
  rw [e]
  exact (mixed_cancel n ha hb (show par (star (ann i)*ann i) = star (ann i)*ann i by
    rw [ann_number,par_diag])).2.2

end PriceOfLocality.RingCAR
