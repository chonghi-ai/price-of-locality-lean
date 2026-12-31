import PriceOfLocality.P6Gap

/-! An explicit centered occupation operator and an odd eigenvector,
with their different decay rates. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

def centeredNumber (n : Fin N → ℝ) (i : Fin N) :=
  star (ann i) * ann i - (n i:ℂ) • (1:Op N)

def centerCode (i : Fin N) : Code N :=
  fun j => if j = i then (true,true) else (false,false)

theorem modeVec_center (n : Fin N → ℝ) (i : Fin N) :
    modeVec n (centerCode i) = centeredNumber n i := by
  ext b c
  rw [centeredNumber,ann_number,Matrix.sub_apply,Matrix.diagonal_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,modeVec,Matrix.of_apply]
  by_cases h : b = c
  · subst c
    rw [prod_eq_single i]
    · simp [jwTwist,jwSign_mul,centerCode,factor]
    · intro j _ hj
      simp [centerCode,hj,factor]
    · simp
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ j)]
    · simp [h]
    · by_cases he : j = i
      · subst j; simp [centerCode,factor,hj]
      · simp [centerCode,he,factor,hj]

theorem centered_eigen (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i) (i : Fin N) :
    let A := centeredNumber (occRate l g) i
    A ≠ 0 ∧ par A = A ∧
    adjModes e l g A = (-((l i:ℂ)+g i)) • A ∧
    ev (density (occRate l g)) A = 0 := by
  have hs : parityCode (centerCode i) = 1 := by
    apply prod_eq_one
    intro j _
    by_cases h : j = i <;> simp [centerCode,h,bitSign]
  have hv : spectrumValue e l g (centerCode i) = -((l i:ℂ)+g i) := by
    rw [spectrumValue,sum_eq_single i]
    · simp [centerCode,eigenTerm]
    · exact fun j _ hj => by simp [centerCode,hj,eigenTerm]
    · simp
  dsimp only
  rw [←modeVec_center]
  refine ⟨modeVec_ne_zero _ _,?_,?_,?_⟩
  · rw [mode_par,hs,one_smul]
  · rw [mode_eigen e l g hp,hv]
  · rw [modeVec_center,centeredNumber,ev_sub,ev_smul,occupation]
    simp [ev,trace_density]

theorem odd_eigen (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i) (i : Fin N) :
    ∃ X : Op N, X ≠ 0 ∧ par X = -X ∧
      adjModes e l g X = (-((l i:ℂ)+g i)/2-Complex.I*e i) • X := by
  let z : Code N := fun j => if j = i then (false,true) else (false,false)
  have hs : parityCode z = -1 := by
    rw [parityCode,prod_eq_single i]
    · simp [z,bitSign]
    · exact fun j _ hj => by simp [z,hj,bitSign]
    · simp
  have hv : spectrumValue e l g z = -((l i:ℂ)+g i)/2-Complex.I*e i := by
    rw [spectrumValue,sum_eq_single i]
    · simp [z,eigenTerm,sub_eq_add_neg]
    · exact fun j _ hj => by simp [z,hj,eigenTerm]
    · simp
  exact ⟨modeVec (occRate l g) z, modeVec_ne_zero _ _,by rw [mode_par,hs,neg_one_smul],
    by rw [mode_eigen e l g hp,hv]⟩

end PriceOfLocality.RingCAR
