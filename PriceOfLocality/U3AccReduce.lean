import PriceOfLocality.U3AccCore
import PriceOfLocality.U1Mono

/-! The strict slack ensures positive padding. This file reduces global
accuracy to the ratio estimate only on the part outside the core. -/
noncomputable section
namespace PriceOfLocality.U3
open Real

theorem margin_pos {h δ : ℝ} (hh : 0 < h) (hr : U1.delta h < δ)
    (hu : δ < 1/2) : 0 < margin h δ :=
  margin_pos_of (U1.ripple_pos hh) hr hu

theorem padding_pos {h δ : ℝ} (hh : 0 < h) (hr : U1.delta h < δ)
    (hu : δ < 1/2) : 0 < padding h δ :=
  (padding_spec_of hh (margin_pos hh hr hu)).1

theorem full_accuracy_of_ratio {h δ : ℝ} (hh : 0 < h) (hr : U1.delta h < δ)
    (hu : δ < 1/2) (b : ℝ)
    (ht : let N := coreSize h δ
          let k := U2.tailLength N b (padding h δ) h
          ∀ x : ℝ, U2.coreZ N k h ≤ x → x ≤ max b (2*(N:ℝ)) →
            U2.edgeProduct (U2.coreZeros N k h) x ≤ δ/(1-δ)) :
    let N := coreSize h δ
    let k := U2.tailLength N b (padding h δ) h
    let s := U2.coreZeros N k h
    ∀ x : ℝ, |x| ≤ max b (2*(N:ℝ)) → |occ s x - U2.occupation (2*x)| ≤ δ := by
  let N := coreSize h δ
  let k := U2.tailLength N b (padding h δ) h
  let s := U2.coreZeros N k h
  let Z := U2.coreZ N k h
  have hN := coreSize_one h δ
  have hp := U2.coreZ_positive hN k hh
  have hs : ∀ z ∈ s, 0 < z := fun z hz =>
    hp.trans_le (U2.coreZeros_lower hN k hh z hz)
  have hd := (U1.delta_pos hh).trans hr
  have hz := coreSize_control hd (U2.coreZ_lower N k hh)
  have he (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ max b (2*(N:ℝ))) :
      |occ s x - U2.occupation (2*x)| ≤ δ := by
    rcases lt_or_ge x Z with hxz|hxz
    · exact core_accuracy hh hd k hx hxz
    · exact outer_accuracy hs hp hxz (max_le_iff.mp hz).2 (by linarith only [hu]) (ht x hxz hx')
  dsimp only
  intro x hx
  rcases le_total 0 x with h'|h'
  · exact he x h' ((le_abs_self x).trans hx)
  · have hv := he (-x) (neg_nonneg.mpr h') ((neg_le_abs x).trans hx)
    rwa [occ_symm hs,occupation_symm, sub_sub_sub_cancel_left,abs_sub_comm] at hv

end PriceOfLocality.U3
