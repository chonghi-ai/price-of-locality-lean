import PriceOfLocality.P6Eigen

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

def bitSign (z : Bool × Bool) : ℂ := if z.1 = z.2 then 1 else -1
def parityCode (z : Code N) : ℂ := ∏ i, bitSign (z i)

theorem bitSign_factor (n : ℝ) (z : Bool × Bool) (b c : Bool) :
    (if b then (-1:ℂ) else 1) * (if c then (-1:ℂ) else 1) * factor n z (b,c) =
      bitSign z * factor n z (b,c) := by
  rcases z with ⟨_|_,_|_⟩ <;> cases b <;> cases c <;> simp [bitSign,factor]

theorem mode_par (n : Fin N → ℝ) (z : Code N) :
    par (modeVec n z) = parityCode z • modeVec n z := by
  ext b c
  rw [par,parityOp,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,
    modeVec,Matrix.of_apply]
  calc
    _ = jwTwist b c * ((signAll b * signAll c) * ∏ i, factor (n i) (z i) (b i,c i)) := by ring
    _ = jwTwist b c * (parityCode z * ∏ i, factor (n i) (z i) (b i,c i)) := by
      simp only [signAll,parityCode,← prod_mul_distrib,bitSign_factor]
    _ = _ := by ring

theorem coord_smul (n : Fin N → ℝ) (z : Code N) (a : ℂ) (X : Op N) :
    coord n z (a • X) = a * coord n z X := by
  simp only [coord,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem coord_diag (n : Fin N → ℝ) (z : Code N) (a : Code N → ℂ) :
    coord n z (∑ y, a y • modeVec n y) = a z := by
  trans ∑ y, coord n z (a y • modeVec n y)
  · simp only [coord,Matrix.sum_apply,Finset.mul_sum]
    rw [sum_comm]
  simp [coord_smul,coord_basis]

theorem diagonal_adj (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i)
    (a : Code N → ℂ) :
    adjModes e l g (∑ y, a y • modeVec (occRate l g) y) =
    ∑ y, (a y * spectrumValue e l g y) • modeVec (occRate l g) y := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro ρ
  change ev ρ _ = ev ρ _
  rw [← modes_dual]
  change ev (modeGen e l g ρ) _ = _
  rw [ev_sum,ev_sum]
  apply sum_congr rfl
  intro z _
  rw [ev_smul,ev_smul,ev, modes_dual, mode_eigen e l g hp, ev_smul, mul_assoc]

theorem diagonal_par (n : Fin N → ℝ) (a : Code N → ℂ) :
    par (∑ y, a y • modeVec n y) = ∑ y, (a y * parityCode y) • modeVec n y := by
  simp only [par,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  apply sum_congr rfl
  intro y _
  rw [mul_smul,← mode_par]
  rfl

end PriceOfLocality.RingCAR
