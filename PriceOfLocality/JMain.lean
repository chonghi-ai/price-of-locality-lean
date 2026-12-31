import PriceOfLocality.JConstruct
import PriceOfLocality.JSpacing
import PriceOfLocality.U3AccJoin
import PriceOfLocality.U3Cost

/-! Theorem 2.1 for the continuous-symbol optimization. No external
special-function input is used to construct the pair at fixed spacing. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Polynomial

theorem fixed_spacing {δ₀ δ h A F : ℝ} (hh : 0 < h) (hr : U1.delta h < δ₀)
    (hd : δ₀ < δ) (hu : δ < 1/2) (ha : 2/h < A) (hf : 1/h < F) :
    Construct δ F A := by
  let N := U3.coreSize h δ₀
  let D := U3.padding h δ₀
  have hN : 1 ≤ N := U3.coreSize_one h δ₀
  have hD : 0 < D := U3.padding_pos hh hr (hd.trans hu)
  obtain ⟨K,hK,H⟩ := U3.cost_asymptotic hN hh hD
  apply build_at_scale hd hh ha hf hK
  intro b hb
  let k := U2.tailLength N b D h
  let s := U2.coreZeros N k h
  have hi := abs_le.mp (H b hb).1
  exact ⟨2*(N+k),U3.qPoly s b,U3.oPoly s b,U3.accurate hh hr (hd.trans hu) b hb,
    (sub_le_iff_le_add'.mp hi.2),(H b hb).2⟩

theorem construct (hp : Ell.thetaProduct) (hn : Ell.thetaNome)
    {δ A ε : ℝ} (hd : 0 < δ) (hu : δ < 1/2) (ha : 2*coeff δ < A) (he : 0 < ε) :
    Construct δ (coeff δ + ε) A := by
  obtain ⟨h,δ₀,hh,hr,hs,hA,hF⟩ := choose_spacing hp hn hd hu ha he
  exact fixed_spacing hh hr hs hu hA (by linarith)

theorem upper_rate (hp : Ell.thetaProduct) (hn : Ell.thetaNome)
    {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) : UpperRate δ (coeff δ) :=
  fun _ ha _ he => constructed_value (construct hp hn hd hu ha he)

/-- (2.9) includes the case of an empty feasible set. The logarithmic
form of (2.10) is used only in the eventual positive regime. -/
theorem sharp_range_gap (hs : Lower.separation Ell.mu) (hp : Ell.thetaProduct)
    (hn : Ell.thetaNome) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) :
    (∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      circValue m δ β ≤ exp (-((coeff δ-ε)*(log (β/m))^2))) ∧
    (∀ A : ℝ, 2*coeff δ < A → ∀ ε : ℝ, 0 < ε → Construct δ (coeff δ+ε) A ∧
      ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
        A*log (β/m) ≤ (m:ℝ) → 0 < circValue m δ β ∧
        |log (1/circValue m δ β)/(log (β/m))^2 - coeff δ| ≤ ε) :=
  ⟨lower_rate hs hd hu,fun _ ha _ he =>
    ⟨construct hp hn hd hu ha he,
      uniform_limit (lower_rate hs hd hu) (upper_rate hp hn hd hu) ha he⟩⟩

end PriceOfLocality.Joint
