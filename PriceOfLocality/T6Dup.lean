import PriceOfLocality.T6Pair

/-! Duplication identities by exact changes of indices on the even sublattice. -/
noncomputable section
namespace PriceOfLocality.Ell
open Set

theorem theta_square_mem {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : q^2 ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos hq.1 2, pow_lt_one₀ hq.1.le hq.2 (by decide)⟩

theorem theta_dup_A {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    2 * theta3 (q^2)^2 = theta3 q ^ 2 + theta4 q ^ 2 := by
  have h := theta3_sum hq
  have k := theta4_sum hq
  have m := theta3_sum (theta_square_mem hq)
  have a := (theta_sum_mul h h).add (theta_sum_mul k k)
  have b := (theta_sum_mul m m).mul_left 2
  rw [sq (theta3 (q^2)),sq (theta3 q),sq (theta4 q)]
  apply HasSum.unique _ a
  apply (thetaDiag_inj.hasSum_iff ?_).mp
  · apply b.congr_fun
    rintro ⟨i,j⟩
    simp only [Function.comp_apply, thetaDiag, thetaSign_sum, thetaSign_sub,
      ←thetaTerm_pair]
    linear_combination (thetaSign j)^2 * thetaTerm q (i+j) * thetaTerm q (i-j) *
      thetaSign_sq i + thetaTerm q (i+j) * thetaTerm q (i-j) * thetaSign_sq j
  · rintro ⟨i,j⟩ hi
    dsimp
    rw [thetaDiag_external i j hi]
    linear_combination -thetaTerm q i * thetaTerm q j * thetaSign_sq j

theorem theta_dup_B {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    theta4 (q^2)^2 = theta3 q * theta4 q := by
  have h := theta3_sum hq
  have k := theta4_sum hq
  have m := theta4_sum (theta_square_mem hq)
  have a := (theta_sum_mul h k).add (theta_sum_mul k h)
  have b := (theta_sum_mul m m).mul_left 2
  suffices 2 * (theta4 (q^2) * theta4 (q^2)) =
      theta3 q * theta4 q + theta4 q * theta3 q by linarith
  apply HasSum.unique _ a
  apply (thetaDiag_inj.hasSum_iff ?_).mp
  · apply b.congr_fun
    rintro ⟨i,j⟩
    simp only [Function.comp_apply, thetaDiag, thetaSign_sum, thetaSign_sub]
    linear_combination 2 * thetaSign i * thetaSign j * thetaTerm_pair q i j
  · rintro ⟨i,j⟩ hi
    dsimp
    rw [thetaDiag_external i j hi]
    ring

end PriceOfLocality.Ell
