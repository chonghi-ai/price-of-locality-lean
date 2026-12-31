import PriceOfLocality.Q6Base

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain

theorem single_flip (b c : Config k) (j : Fin k) :
    single b c (1:ℂ) = jwSign j b • ((ann j + star (ann j)) * single (flipAt j b) c 1) := by
  ext x y
  rw [smul_apply,smul_eq_mul,add_mul,add_apply,ann_mul_apply,ann_star_mul_apply,← add_mul]
  have eq : flipAt j b = flipAt j x ↔ b = x :=
    ⟨fun h => by simpa only [flipAt_flipAt] using congrArg (flipAt j) h,by rintro rfl; rfl⟩
  simp only [single_apply,eq]
  split
  · next hx =>
      rw [← hx.1]
      cases b j <;> simp [jwSign_mul]
  · simp

def filterProj (b : Config k) (S : Finset (Fin k)) : Op k :=
  diagonal fun c => ∏ i ∈ S, if b i = c i then (1:ℂ) else 0

theorem proj_single (b : Config k) : filterProj b univ = single b b 1 := by
  ext x y
  rw [filterProj,diagonal_apply,single_apply,prod_boole]
  simp only [mem_univ,forall_const,← funext_iff]
  by_cases h : x = y
  · simp [h]
  by_cases g : b = x
  · subst x; simp [h]
  simp [h,g]

theorem proj_insert (b : Config k) (j : Fin k) (S : Finset (Fin k)) (hj : j ∉ S) :
    filterProj b (insert j S) = (if b j then star (ann j) * ann j else ann j * star (ann j))
      * filterProj b S := by
  ext x y
  cases h : b j <;> simp only [filterProj,h,ite_true,Bool.false_eq_true,ite_false,ann_number,
    ann_hole,diagonal_mul_diagonal,diagonal_apply,prod_insert hj] <;>
      cases x j <;> simp

theorem left_induct (P : Op k → Prop) (hone : P 1) (hadd : ∀ X Y, P X → P Y → P (X+Y))
    (hsm : ∀ (z : ℂ) X, P X → P (z • X)) (hl : ∀ c i X, P X → P (mode c i * X))
    (X : Op k) : P X := by
  have h0 : P 0 := by simpa using hsm 0 1 hone
  have hp (b : Config k) (S : Finset (Fin k)) : P (filterProj b S) := by
    induction S using Finset.induction_on with
    | empty => simpa [filterProj,← diagonal_one] using hone
    | @insert j S hj ih =>
      rw [proj_insert b j S hj]
      split <;> rw [mul_assoc]
      · exact hl true j _ (hl false j _ ih)
      · exact hl false j _ (hl true j _ ih)
  have hs (c : Config k) (S : Finset (Fin k)) (b : Config k) (h : ∀ i ∉ S, b i = c i) :
      P (single b c 1) := by
    induction S using Finset.induction_on generalizing b with
    | empty =>
      have : b = c := funext fun i => h i (by simp)
      rw [this,← proj_single]
      exact hp _ _
    | @insert i S hi ih =>
      by_cases he : b i = c i
      · apply ih
        exact fun j hj => if hj' : j = i then hj'.symm ▸ he else h j (by simp [hj,hj'])
      have he' : P (single (flipAt i b) c 1) := by
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j; rw [flipAt_self]; cases hb : b i <;> cases hc : c i <;> simp_all
        rw [flipAt_other e,h j (by simp [hj,e])]
      rw [single_flip b c i,add_mul]
      exact hsm _ _ (hadd _ _ (hl false i _ he') (hl true i _ he'))
  have sum (s : Finset (Config k)) (f : Config k → Op k) (hf : ∀ i, P (f i)) :
      P (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert i s hi ih => rw [sum_insert hi]; exact hadd _ _ (hf i) ih
  rw [matrix_eq_sum_single X]
  apply sum
  intro b
  apply sum
  intro c
  simpa using hsm (X b c) _ (hs c univ b (by simp))

end PriceOfLocality.Marginal
