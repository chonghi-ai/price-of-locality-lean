import PriceOfLocality.U3Exact
import PriceOfLocality.USoftBound
import PriceOfLocality.U3AccJoin
import Mathlib.NumberTheory.ZetaValues

/-! Close the integral and finite cost with the actual arithmetic series.
The symbol δ₀ is the slack accuracy in Theorem 6.4. -/
noncomputable section
namespace PriceOfLocality.U3
open Real

theorem soft_integral (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, log (1+exp (-x))) ≤ π^2/12 :=
  soft_bound_of_basel hasSum_zeta_two R hR

theorem finite_bound {N : ℕ} (hN : 1 ≤ N) {h D b : ℝ}
    (hh : 0 < h) (hb : 1 ≤ b) :
    let k := U2.tailLength N b D h
    let s := U2.coreZeros N k h
    let L := log (max b (2*(N:ℝ))/(2*N))
    log (1 / gap (qPoly s b)) ≤ (1/h)*(L+h/2)^2 +
      2*((N:ℝ)-1)*log (1 + max b (2*(N:ℝ))/(2*N)) + π^2/(3*h) :=
  exact_cost soft_integral hN hh hb

theorem explicit_family {h δ₀ : ℝ} (hh : 0 < h) (hr : U1.delta h < δ₀)
    (hu : δ₀ < 1/2) {b : ℝ} (hb : 1 ≤ b) :
    let N := coreSize h δ₀
    let D := padding h δ₀
    let k := U2.tailLength N b D h
    let s := U2.coreZeros N k h
    let L := log (max b (2*(N:ℝ))/(2*N))
    let m := 2*(N+k)
    let q := qPoly s b
    let o := oPoly s b
    1 ≤ N ∧ 0 < D ∧ PolFeasible m δ₀ b q o ∧ bandMax q = 1 ∧
      0 < gap q ∧ gap q ≤ circValue m δ₀ b ∧
      log (1 / gap q) ≤ (1/h)*(L+h/2)^2 +
        2*((N:ℝ)-1)*log (1 + max b (2*(N:ℝ))/(2*N)) + π^2/(3*h) := by
  have hN := coreSize_one h δ₀
  have hD := padding_pos hh hr hu
  have hp := accurate hh hr hu b hb
  have hn := (finite_structure hN hh hD hb).2.2.2.2.2.2.2.1
  have hv := hp.toCirc
  have hg := hp.lift_extrema.2.2
  refine ⟨hN,hD,hp,hn,hg ▸ hv.gap_mem.1,?_,finite_bound hN hh hb⟩
  rw [← hg]
  exact (circValue_lub _ _ _).1 (Set.mem_insert_of_mem _ ⟨_,_,hv,rfl⟩)

end PriceOfLocality.U3
