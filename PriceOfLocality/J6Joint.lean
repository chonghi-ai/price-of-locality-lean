import PriceOfLocality.S6Separation
import PriceOfLocality.T6Nome
import PriceOfLocality.LT04

noncomputable section
namespace PriceOfLocality.Joint
open Real Filter Topology Asymptotics

theorem grid_ratio_v7 {h : ℝ} (hh : 0 < h) :
    U1.ripple h = Ell.thetaRatio (exp (-(h/2))) := Ell.grid_ratio Ell.thetaProduct_proved hh

theorem lower_rate_v7 {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) : LowerRate δ (coeff δ) :=
  lower_rate Ell.positive_separation hd hu

theorem unique_spacing_v7 {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) :
    ∃ H : ℝ, 0 < H ∧ U1.delta H = δ ∧ 1/H = coeff δ ∧
      (∀ h : ℝ, 0 < h → U1.delta h = δ → h = H) ∧
      (∀ h : ℝ, 0 < h → (U1.delta h < δ ↔ h < H)) :=
  unique_spacing Ell.thetaProduct_proved Ell.thetaNome_proved hd hu

theorem choose_spacing_v7 {δ ε A : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) (ha : 2*coeff δ < A) (he : 0 < ε) :
    ∃ h δ₀ : ℝ, 0 < h ∧ U1.delta h < δ₀ ∧ δ₀ < δ ∧ 2/h < A ∧
      1/h < coeff δ + ε/2 :=
  choose_spacing Ell.thetaProduct_proved Ell.thetaNome_proved hd hu ha he

theorem construct_v7 {δ A ε : ℝ} (hd : 0 < δ) (hu : δ < 1/2) (ha : 2*coeff δ < A) (he : 0 < ε) :
    Construct δ (coeff δ + ε) A :=
  construct Ell.thetaProduct_proved Ell.thetaNome_proved hd hu ha he

theorem upper_rate_v7 {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) : UpperRate δ (coeff δ) :=
  upper_rate Ell.thetaProduct_proved Ell.thetaNome_proved hd hu

theorem sharp_range_gap_v7 {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) :
    (∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      circValue m δ β ≤ exp (-((coeff δ-ε)*(log (β/m))^2))) ∧
    (∀ A : ℝ, 2*coeff δ < A → ∀ ε : ℝ, 0 < ε → Construct δ (coeff δ+ε) A ∧
      ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
        A*log (β/m) ≤ (m:ℝ) → 0 < circValue m δ β ∧
        |log (1/circValue m δ β)/(log (β/m))^2 - coeff δ| ≤ ε) :=
  sharp_range_gap Ell.positive_separation Ell.thetaProduct_proved Ell.thetaNome_proved hd hu

theorem sample_region_v7 {δ A : ℝ} (hd : 0 < δ) (hu : δ < 1/2)
    (ha : 2*coeff δ < A) :
    ∃ X : ℝ, ∀ (x : ℝ) (m : ℕ), X ≤ x → 1 ≤ m → A*x ≤ m →
      log ((m * exp x) / (m:ℝ)) = x ∧
      0 < circValue m δ (m*exp x) ∧ circValue m δ (m*exp x) < 1 :=
  sample_region Ell.positive_separation Ell.thetaProduct_proved Ell.thetaNome_proved hd hu ha

variable {δ θ r A ε : ℝ}

theorem inverse_ratio_v7 (hd : 0 < δ) (hu : δ < 1/2) (ht : 0 < θ) :
    Tendsto (fun β : ℝ => β / J2.minRange δ θ β) atTop atTop :=
  inverse_ratio Ell.thetaProduct_proved Ell.thetaNome_proved hd hu ht

theorem polynomial_range_v7 (hd : 0 < δ) (hu : δ < 1/2) (ht : 0 < θ) :
    Tendsto (fun β : ℝ => log (β / J2.minRange δ θ β) / √(log β))
      atTop (𝓝 (√(θ / coeff δ))) ∧
    ∃ E : ℝ → ℝ, E =o[atTop] (fun β : ℝ => √(log β)) ∧ ∀ β : ℝ, 1 < β →
      log (β / J2.minRange δ θ β) = √(θ / coeff δ * log β) + E β ∧
      (J2.minRange δ θ β : ℝ) = β * exp (-(√(θ / coeff δ * log β)) - E β) :=
  polynomial_range Ell.positive_separation Ell.thetaProduct_proved Ell.thetaNome_proved hd hu ht

theorem interior_lower_v7 (hd : 0 < δ) (hu : δ < 1/2)
    (hr : 0 ≤ r ∧ r < 1) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → fillValue m δ β t ≤ exp (-((coeff δ-ε)*(log (β/m))^2)) :=
  interior_lower Ell.positive_separation hd hu hr he

theorem interior_upper_v7 (hd : 0 < δ) (hu : δ < 1/2) (hr : 0 ≤ r ∧ r < 1) (ha : 2*coeff δ < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) →
      exp (-((coeff δ+ε)*(log (β/m))^2)) ≤ fillValue m δ β t :=
  interior_upper Ell.thetaProduct_proved Ell.thetaNome_proved hd hu hr ha he

theorem interior_limit_v7 (hd : 0 < δ) (hu : δ < 1/2) (hr : 0 ≤ r ∧ r < 1)
    (ha : 2*coeff δ < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) → 0 < fillValue m δ β t ∧
      |log (1/fillValue m δ β t)/(log (β/m))^2 - coeff δ| ≤ ε :=
  interior_limit Ell.positive_separation Ell.thetaProduct_proved Ell.thetaNome_proved hd hu hr ha he

end PriceOfLocality.Joint
