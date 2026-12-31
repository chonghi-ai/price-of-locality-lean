import PriceOfLocality.U3AccReduce
import PriceOfLocality.U3AccTail

/-! Uniform accuracy of the explicit family, including all roots. -/
noncomputable section
namespace PriceOfLocality.U3
open Real

/-- (6.10), in fact up to the enlarged endpoint used in the proof. -/
theorem full_accuracy {h δ : ℝ} (hh : 0 < h) (hr : U1.delta h < δ)
    (hu : δ < 1/2) (b : ℝ) :
    let N := coreSize h δ
    let k := U2.tailLength N b (padding h δ) h
    let s := U2.coreZeros N k h
    ∀ x : ℝ, |x| ≤ max b (2*(N:ℝ)) → |occ s x - U2.occupation (2*x)| ≤ δ := by
  apply full_accuracy_of_ratio hh hr hu b
  dsimp only
  intro x hx hx'
  have hN := coreSize_one h δ
  have hD := padding_spec_of hh (margin_pos hh hr hu)
  have hp := (U2.coreZ_positive hN _ hh).trans_le hx
  exact U1.tail_ratio hN hh hD.1 ((U1.delta_pos hh).trans hr)
    (by linarith only [hu]) (coreSize_nu h δ) hD.2.le hx (tail_spacing hN hh hp hx')

/-- (6.11) with its actual error bound. Here δ denotes the intermediate
accuracy δ₀ of Theorem 6.4. -/
theorem accurate {h δ : ℝ} (hh : 0 < h) (hr : U1.delta h < δ)
    (hu : δ < 1/2) (b : ℝ) (hb : 1 ≤ b) :
    let N := coreSize h δ
    let D := padding h δ
    let k := U2.tailLength N b D h
    let s := U2.coreZeros N k h
    PolFeasible (2*(N+k)) δ b (qPoly s b) (oPoly s b) := by
  apply feasible_of_accuracy (coreSize_one h δ) hh hb
  intro x hx
  exact full_accuracy hh hr hu b x (hx.trans (le_max_left _ _))

end PriceOfLocality.U3
