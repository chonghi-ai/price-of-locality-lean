import PriceOfLocality.FJW

/-! The joint commutant of the modes consists only of scalar matrices. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset

variable {N : ℕ}

theorem number_commutes_diagonal (A : Op N)
    (hn : ∀ i, A * (star (ann i) * ann i) = (star (ann i) * ann i) * A)
    (b c : Config N) (hne : b ≠ c) : A b c = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ c i := by
    by_contra! h
    exact hne (funext h)
  have eq := congrArg (fun X : Op N => X b c) (hn i)
  dsimp only at eq
  rw [ann_number,Matrix.mul_diagonal,Matrix.diagonal_mul] at eq
  cases hb : b i <;> cases hc : c i <;> simp [hb,hc] at hi eq
  · exact eq
  · exact eq.symm

theorem ann_commutes_flip (A : Op N) (ha : ∀ i, A * ann i = ann i * A)
    (hc : ∀ i, A * star (ann i) = star (ann i) * A)
    (i : Fin N) (b : Config N) : A b b = A (flipAt i b) (flipAt i b) := by
  apply mul_left_cancel₀ (jwSign_ne i b)
  rw [mul_comm (jwSign i b) (A b b)]
  cases hb : b i
  · have he := congrArg (fun X : Op N => X b (flipAt i b)) (ha i)
    dsimp only at he
    simpa only [mul_ann_apply,ann_mul_apply,flipAt_flipAt,flipAt_self,jwSign_same,hb,
      Bool.not_false, if_true, Bool.false_eq_true, if_false] using he
  · have he := congrArg (fun X : Op N => X b (flipAt i b)) (hc i)
    dsimp only at he
    simpa only [mul_ann_star_apply,ann_star_mul_apply,flipAt_flipAt,flipAt_self,jwSign_same,hb,
      Bool.not_true, if_true, Bool.false_eq_true, if_false] using he

theorem flip_invariant_const (f : Config N → ℂ) (h : ∀ i b, f b = f (flipAt i b))
    (b c : Config N) : f b = f c := by
  suffices ∀ (s : Finset (Fin N)) (u : Config N), (∀ i, i ∉ s → u i = c i) → f u = f c from
    this univ b (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    have eq : u = c := funext fun i => hu i (notMem_empty i)
    rw [eq]
  | @insert i s _ ih =>
    intro u hu
    by_cases he : u i = c i
    · apply ih
      intro j hj
      by_cases he' : j = i
      · rwa [he']
      exact hu j (by simp [he',hj])
    · rw [h i u]
      apply ih
      intro j hj
      by_cases he' : j = i
      · subst j
        rw [flipAt_self]
        cases hx : u i <;> cases hy : c i <;> simp_all
      rw [flipAt_other he']
      exact hu j (by simp [he',hj])

theorem ann_scalar (A : Op N) (ha : ∀ i, A * ann i = ann i * A)
    (hc : ∀ i, A * star (ann i) = star (ann i) * A) :
    ∃ z : ℂ, A = z • (1 : Op N) := by
  have hn (i : Fin N) : A * (star (ann i) * ann i) = (star (ann i) * ann i) * A := by
    rw [← mul_assoc, hc, mul_assoc, ha, ← mul_assoc]
  let vac : Config N := fun _ => false
  refine ⟨A vac vac, ?_⟩
  ext b c
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : b = c
  · subst c
    rw [if_pos rfl,mul_one]
    exact flip_invariant_const (fun v => A v v) (ann_commutes_flip A ha hc) b vac
  rw [if_neg h, mul_zero]
  exact number_commutes_diagonal A hn b c h

end PriceOfLocality.RingCAR
