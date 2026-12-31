import PriceOfLocality.P6Entry
import PriceOfLocality.P6Basis

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

def spectrumValue (e l g : Fin N → ℝ) (z : Code N) := ∑ i, eigenTerm (e i) (l i) (g i) (z i)
def adjModes (e l g : Fin N → ℝ) (A : Op N) := ∑ i, modePiece i (e i) (l i) (g i) A

theorem mode_eigen (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i) (z : Code N) :
    adjModes e l g (modeVec (occRate l g) z) =
      spectrumValue e l g z • modeVec (occRate l g) z := by
  rw [adjModes,spectrumValue,sum_smul]
  apply sum_congr rfl
  intro i _
  let n := occRate l g
  have h : (l i:ℂ) * n i = g i * (1-(n i:ℂ)) := by
    have hb : l i * n i = g i * (1 - n i) := by
      unfold n occRate
      have hh := hp i
      field_simp
      ring
    exact_mod_cast hb
  ext b c
  rw [modePiece_apply,Matrix.smul_apply,smul_eq_mul]
  let rest (u v : Config N) := ∏ j ∈ univ.erase i, factor (n j) (z j) (u j,v j)
  have eq (u v : Config N) : modeVec n z u v =
      jwTwist u v * rest u v * factor (n i) (z i) (u i,v i) := by
    rw [modeVec,Matrix.of_apply,← prod_erase_mul _ _ (mem_univ i),← mul_assoc]
  have same : rest (flipAt i b) (flipAt i c) = rest b c := by
    apply prod_congr rfl
    intro j hj
    rw [flipAt_other (mem_erase.mp hj).1,flipAt_other (mem_erase.mp hj).1]
  rw [eq b c,eq (flipAt i b),flipAt_self,flipAt_self,same,← mul_assoc,← mul_assoc,twist_flip]
  exact step_factor _ _ _ _ h _ _ _ _

theorem modes_dual (e l g : Fin N → ℝ) (ρ X : Op N) :
    Matrix.trace (modeGen e l g ρ * X) = ev ρ (adjModes e l g X) := by
  simp only [modeGen,modeH,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Matrix.trace_add,Matrix.trace_sum,Matrix.trace_smul,Matrix.trace_sub,sub_mul,add_mul,
    duality,adjModes,ev_sum,modePiece,ev_add,ev_smul,ev_sub,smul_eq_mul,← sum_sub_distrib,
    sum_add_distrib,mul_sub,Finset.mul_sum]
  rw [← add_assoc]
  apply congrArg (· + _)
  apply congrArg (· + _)
  apply sum_congr rfl
  intro i _
  rw [Matrix.trace_mul_cycle _ ρ X, Matrix.trace_mul_cycle X (star (ann i) * ann i) ρ]
  simp only [ev,mul_assoc]
  ring

end PriceOfLocality.RingCAR
