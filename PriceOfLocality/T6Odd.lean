import PriceOfLocality.T6Half

/-! Reindex the complementary (odd) sublattice. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def thetaOdd (p : ℤ × ℤ) : ℤ × ℤ := (p.1+p.2+1,p.1-p.2)

theorem thetaOdd_inj : Function.Injective thetaOdd := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [thetaOdd,Prod.mk.injEq] at h ⊢
  omega

theorem thetaOdd_external (i j : ℤ) (h : (i,j) ∉ range thetaOdd) :
    thetaSign i = thetaSign j := by
  have hc : (i-1,j) ∉ range thetaDiag := by
    rintro ⟨⟨k,l⟩,he⟩
    apply h
    refine ⟨(k,l),?_⟩
    simp only [thetaDiag,thetaOdd,Prod.mk.injEq] at he ⊢
    omega
  rw [← sub_add_cancel i 1,thetaSign_sum,thetaDiag_external _ _ hc,
    show thetaSign 1 = -1 by norm_num [thetaSign]]
  ring

theorem theta_dup_C {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    2 * theta2 (q^2)^2 = theta3 q ^ 2 - theta4 q ^ 2 := by
  have h := theta3_sum hq
  have k := theta4_sum hq
  have m := thetaHalf_sum hq
  have a := (theta_sum_mul h h).sub (theta_sum_mul k k)
  have b := (theta_sum_mul m m).mul_left 2
  rw [sq (theta2 (q^2)),sq (theta3 q),sq (theta4 q)]
  apply HasSum.unique _ a
  apply (thetaOdd_inj.hasSum_iff ?_).mp
  · apply b.congr_fun
    rintro ⟨i,j⟩
    simp only [Function.comp_apply,thetaOdd,thetaSign_sum,thetaSign_sub,
      show thetaSign 1 = -1 by norm_num [thetaSign],←thetaHalf_pair hq.1.le]
    linear_combination (thetaSign j)^2 * thetaTerm q (i+j+1) * thetaTerm q (i-j) *
      thetaSign_sq i + thetaTerm q (i+j+1) * thetaTerm q (i-j) * thetaSign_sq j
  · rintro ⟨i,j⟩ hi
    dsimp
    rw [thetaOdd_external i j hi]
    linear_combination -thetaTerm q i * thetaTerm q j * thetaSign_sq j

theorem theta_factors {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    theta3 q ^ 2 = theta3 (q^2)^2 + theta2 (q^2)^2 ∧
    theta4 q ^ 2 = theta3 (q^2)^2 - theta2 (q^2)^2 := by
  constructor <;> linarith only [theta_dup_A hq,theta_dup_C hq]

theorem theta2_ratio {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    (theta2 (q^2) / theta3 (q^2))^2 =
      (1-thetaRatio q ^ 2)/(1+thetaRatio q ^ 2) := by
  have h := (theta_series hq).2.2
  have hp := (theta_series (theta_square_mem hq)).2.2
  rw [div_pow,div_eq_div_iff (by positivity) (by positivity),thetaRatio,div_pow]
  field_simp
  linear_combination (theta3 q ^ 2 + theta4 q ^ 2)/2 * theta_dup_C hq -
    (theta3 q ^ 2 - theta4 q ^ 2)/2 * theta_dup_A hq

end PriceOfLocality.Ell
