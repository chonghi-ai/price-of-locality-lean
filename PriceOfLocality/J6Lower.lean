import PriceOfLocality.S6Separation
import PriceOfLocality.T6Nome
import PriceOfLocality.LT04

noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Set Real

theorem positive_count_v7 {B : ℝ[X]} {m : ℕ} {ε a ρ η : ℝ}
    (hm : 1 ≤ m) (hdeg : B.natDegree ≤ m)
    (hB : ∀ t ∈ band, 0 ≤ B.eval t ∧ B.eval t ≤ 1) (h0 : 0 < B.eval 0)
    (ha : 0 < a) (ha1 : a < 1) (he : 0 < ε) (he1 : ε < 1)
    (hrat : ∀ t ∈ Icc a 1, 0 < B.eval (-t) ∧ B.eval t ≤ ε * B.eval (-t))
    (hr : 0 < ρ) (hrm : ρ ≤ (m:ℝ)) (hη : 0 < η) (hηL : η < log (1 / ε))
    (R : ℝ) (hR : 0 < R) (hRm : R ≤ ρ / (m:ℝ)) :
    2 * (Ell.mu (ε * exp η) / π^2) * max (log (alpha (height B) ρ η * R / a)) 0 ≤
      (count (rootsC B) R : ℝ) :=
  positive_count Ell.muLog Ell.positive_separation hm hdeg hB h0 ha ha1 he he1 hrat hr hrm hη hηL R hR hRm

variable {B q o : ℝ[X]} {m : ℕ} {ε a ρ η δ κ β : ℝ}

theorem positive_bound_v7 (hm : 1 ≤ m) (hdeg : B.natDegree ≤ m)
    (hB : ∀ t ∈ band, 0 ≤ B.eval t ∧ B.eval t ≤ 1) (h0 : 0 < B.eval 0)
    (ha : 0 < a) (ha1 : a < 1) (he : 0 < ε) (he1 : ε < 1)
    (hrat : ∀ t ∈ Icc a 1, 0 < B.eval (-t) ∧ B.eval t ≤ ε * B.eval (-t))
    (hr : 0 < ρ) (hrm : ρ ≤ (m:ℝ)) (hη : 0 < η) (hηL : η < log (1 / ε)) :
    Ell.mu (ε * exp η) / π^2 * (max (log (alpha (height B) ρ η * ρ / ((m:ℝ)*a))) 0)^2 ≤
      height B + ρ :=
  positive_bound Ell.muLog Ell.positive_separation hm hdeg hB h0 ha ha1 he he1 hrat hr hrm hη hηL

theorem thermal_bound_v7 (hf : PolFeasible m δ β q o) (hn : bandMax q = 1)
    (hd : 0 < δ) (hk : 0 < κ) (_hk1 : κ ≤ 1) (hp : (1+κ)*δ < 1/2) (hb : 0 < β)
    (he : 0 < η) (hl : η < cutL δ κ) (h5 : η < 5)
    (hr : 1 ≤ ρ) (hrm : ρ ≤ (m:ℝ)) :
    cutCost Ell.mu δ κ η * (thermalLog (log (β/m)) (thermalY q) δ κ η ρ)^2 ≤ thermalY q + ρ ∧
    thermalY q - log 2 ≤ log (1 / gap q) :=
  thermal_bound Ell.muLog Ell.positive_separation hf hn hd hk _hk1 hp hb he hl h5 hr hrm

theorem uniform_lower_v7 (hd : 0 < δ) (hu : δ < 1/2) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      circValue m δ β ≤ exp (-((costCoeff Ell.mu δ - ε)*(log (β/m))^2)) :=
  uniform_lower Ell.muLog Ell.positive_separation Ell.mu_cont hd hu he

end PriceOfLocality.Lower
