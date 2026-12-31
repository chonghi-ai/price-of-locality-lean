import PriceOfLocality.EllGrid
import PriceOfLocality.EllSep
import PriceOfLocality.U1Mono
import PriceOfLocality.JRates

/-! Fix h with slack for both the degree and the accuracy, before x is chosen. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Set

def coeff := Lower.costCoeff Ell.mu

theorem coeff_pos {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) : 0 < coeff δ :=
  Lower.costCoeff_pos Ell.muLog hd hu

theorem lower_rate (hs : Lower.separation Ell.mu) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) : LowerRate δ (coeff δ) :=
  fun _ he => Ell.lower hs hd hu he

theorem unique_spacing (hp : Ell.thetaProduct) (hn : Ell.thetaNome) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) :
    ∃ H : ℝ, 0 < H ∧ U1.delta H = δ ∧ 1/H = coeff δ ∧
      (∀ h : ℝ, 0 < h → U1.delta h = δ → h = H) ∧
      (∀ h : ℝ, 0 < h → (U1.delta h < δ ↔ h < H)) := by
  obtain ⟨H,hH,hδ,he⟩ := Ell.critical hp hn hd hu
  refine ⟨H,hH,hδ,he,fun h hh heq => ?_,fun h hh => ?_⟩
  · exact U1.delta_strictMono.injOn hh hH (heq.trans hδ.symm)
  · rw [← hδ]
    exact U1.delta_strictMono.lt_iff_lt hh hH

theorem choose_spacing (hp : Ell.thetaProduct) (hn : Ell.thetaNome) {δ ε A : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) (ha : 2*coeff δ < A) (he : 0 < ε) :
    ∃ h δ₀ : ℝ, 0 < h ∧ U1.delta h < δ₀ ∧ δ₀ < δ ∧ 2/h < A ∧
      1/h < coeff δ + ε/2 := by
  obtain ⟨H,hH,_,hcoeff,_,hm⟩ := unique_spacing hp hn hd hu
  obtain ⟨t,ht,hT⟩ := exists_between (show coeff δ < min (A/2) (coeff δ + ε/2)
    from lt_min (by linarith) (by linarith))
  have ht0 := (coeff_pos hd hu).trans ht
  have hh : 0 < 1/t := by positivity
  have hδ := (hm (1/t) hh).mpr (by
    rw [← hcoeff,div_lt_iff₀ hH] at ht
    rw [div_lt_iff₀ ht0,mul_comm]; exact ht)
  refine ⟨1/t,(U1.delta (1/t)+δ)/2,hh,by linarith,by linarith,?_,?_⟩
  · rw [one_div,div_inv_eq_mul]; linarith [(lt_min_iff.mp hT).1]
  · rw [one_div_one_div]; exact (lt_min_iff.mp hT).2

end PriceOfLocality.Joint
