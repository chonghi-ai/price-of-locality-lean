import PriceOfLocality.JMain
import PriceOfLocality.JFill
import PriceOfLocality.J2

/-! Inverse range and interior fillings. The two one-sided statements
expose precisely which external inputs are used. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Filter Topology Asymptotics

variable {δ θ r A ε : ℝ}

theorem inverse_ratio (hp : Ell.thetaProduct) (hn : Ell.thetaNome)
    (hd : 0 < δ) (hu : δ < 1/2) (ht : 0 < θ) :
    Tendsto (fun β : ℝ => β / J2.minRange δ θ β) atTop atTop :=
  J2.ratio_top hd hu (coeff_pos hd hu) ht (upper_rate hp hn hd hu)

theorem polynomial_range (hs : Lower.separation Ell.mu) (hp : Ell.thetaProduct)
    (hn : Ell.thetaNome) (hd : 0 < δ) (hu : δ < 1/2) (ht : 0 < θ) :
    Tendsto (fun β : ℝ => log (β / J2.minRange δ θ β) / √(log β))
      atTop (𝓝 (√(θ / coeff δ))) ∧
    ∃ E : ℝ → ℝ, E =o[atTop] (fun β : ℝ => √(log β)) ∧ ∀ β : ℝ, 1 < β →
      log (β / J2.minRange δ θ β) = √(θ / coeff δ * log β) + E β ∧
      (J2.minRange δ θ β : ℝ) = β * exp (-(√(θ / coeff δ * log β)) - E β) :=
  ⟨J2.polynomial_time hd hu (coeff_pos hd hu) ht (lower_rate hs hd hu)
      (upper_rate hp hn hd hu),
    J2.inverse_gap hd hu (coeff_pos hd hu) ht (lower_rate hs hd hu)
      (upper_rate hp hn hd hu)⟩

theorem interior_lower (hs : Lower.separation Ell.mu) (hd : 0 < δ) (hu : δ < 1/2)
    (hr : 0 ≤ r ∧ r < 1) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → fillValue m δ β t ≤ exp (-((coeff δ-ε)*(log (β/m))^2)) :=
  fill_lower (coeff_pos hd hu) (lower_rate hs hd hu) hr.2 he

theorem interior_upper (hp : Ell.thetaProduct) (hn : Ell.thetaNome)
    (hd : 0 < δ) (hu : δ < 1/2) (hr : 0 ≤ r ∧ r < 1) (ha : 2*coeff δ < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) →
      exp (-((coeff δ+ε)*(log (β/m))^2)) ≤ fillValue m δ β t :=
  fill_upper (coeff_pos hd hu) (upper_rate hp hn hd hu) hr.2 ha he

theorem interior_limit (hs : Lower.separation Ell.mu) (hp : Ell.thetaProduct)
    (hn : Ell.thetaNome) (hd : 0 < δ) (hu : δ < 1/2) (hr : 0 ≤ r ∧ r < 1)
    (ha : 2*coeff δ < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) → 0 < fillValue m δ β t ∧
      |log (1/fillValue m δ β t)/(log (β/m))^2 - coeff δ| ≤ ε :=
  fill_limit (coeff_pos hd hu) (lower_rate hs hd hu) (upper_rate hp hn hd hu) hr.2 ha he

end PriceOfLocality.Joint
