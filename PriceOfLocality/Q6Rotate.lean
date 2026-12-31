import PriceOfLocality.Q6Reset

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

abbrev Uni (k : ℕ) := unitaryGroup (Fin k) ℂ

def packet (u : Fin k → ℂ) : Op k := ∑ i, u i • ann i

def rot (U : Uni k) (j : Fin k) := packet fun i => U.val i j

theorem ortho (U : Uni k) (i j : Fin k) :
    ∑ h, star (U.val h i) * U.val h j = if i = j then 1 else 0 := by
  simpa only [mul_apply,Matrix.star_apply,one_apply] using
    congrArg (fun X : Mat k => X i j) (Unitary.coe_star_mul_self U)

theorem complete (U : Uni k) (i j : Fin k) :
    ∑ h, U.val i h * star (U.val j h) = if i = j then 1 else 0 := by
  simpa only [mul_apply,Matrix.star_apply,one_apply] using
    congrArg (fun X : Mat k => X i j) (Unitary.coe_mul_star_self U)

theorem rot_aa (U : Uni k) (i j : Fin k) :
    rot U i * rot U j + rot U j * rot U i = 0 := by
  unfold rot packet
  rw [bilinear_car]
  simp [ann_anti]

theorem rot_ac (U : Uni k) (i j : Fin k) :
    rot U i * star (rot U j) + star (rot U j) * rot U i = if i = j then 1 else 0 := by
  unfold rot packet
  simp only [star_sum,star_smul]
  rw [bilinear_car ann (fun h => star (ann h))]
  simp only [ann_star_anti,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true,← sum_smul]
  rw [show ∑ h, U.val h i * star (U.val h j) = _ from by
    simp_rw [mul_comm (U.val _ i)]; exact ortho U j i]
  simp [ite_smul,eq_comm]

theorem packet_par (u : Fin k → ℂ) : par (packet u) = -packet u := by
  unfold par packet
  rw [mul_sum,sum_mul,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change par (_ • _) = _
  rw [par_smul,par_ann,smul_neg]

theorem rot_car (U : Uni k) (i : Fin k) : car (rot U i) := by
  refine ⟨packet_par _,?_,by simpa using rot_ac U i i⟩
  have he := rot_aa U i i
  ext b c
  have e := congrArg (fun X : Op k => X b c) he
  simp only [add_apply,zero_apply] at e
  rw [zero_apply]
  linear_combination (norm := ring) e / 2

theorem inv_rot (U : Uni k) (i : Fin k) :
    ∑ j, star (U.val i j) • rot U j = ann i := by
  simp only [rot,packet,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← sum_smul]
  have eq (h : Fin k) : ∑ j, star (U.val i j) * U.val h j = if h = i then 1 else 0 := by
    simp_rw [mul_comm (star _)]
    exact complete U h i
  simp only [eq,ite_smul,zero_smul,one_smul,sum_ite_eq',mem_univ,if_true]

theorem prepare (U : Uni k) (n : Fin k → ℝ) (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Fin k)) : ∃ ρ, valid ρ ∧ ∀ i ∈ S, shift (rot U i) ρ (n i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨density n,valid_density hn, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨ρ,hρ,h⟩ := ih
    refine ⟨reset (rot U i) ρ (n i),reset_valid (rot_car U i) hρ (hn i),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact reset_shift (rot_car U _) _ _
    have ne : j ≠ i := by rintro rfl; contradiction
    exact reset_preserve (h j hj) (rot_aa U j i) (by rw [rot_ac,if_neg ne]) _


end PriceOfLocality.Marginal
