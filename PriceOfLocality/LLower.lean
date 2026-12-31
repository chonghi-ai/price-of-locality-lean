import PriceOfLocality.LCount
import PriceOfLocality.LPositiveBound
import PriceOfLocality.LUniform

/-! Theorems 5.4–5.5 and Corollary 5.6 under the explicit classical inputs
(5.8) and the positive-root specialization of (5.10). Continuity of μ is
used only at the final uniform threshold. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Set Real

variable {μ : ℝ → ℝ} {B q o : ℝ[X]} {m : ℕ} {ε a ρ η δ κ β : ℝ}

/-- Theorem 5.4, (5.13), integrating (5.12) for the original roots. -/
theorem positive_bound (hμ : muLog μ) (hsep : separation μ)
    (hm : 1 ≤ m) (hdeg : B.natDegree ≤ m)
    (hB : ∀ t ∈ band, 0 ≤ B.eval t ∧ B.eval t ≤ 1) (h0 : 0 < B.eval 0)
    (ha : 0 < a) (ha1 : a < 1) (he : 0 < ε) (he1 : ε < 1)
    (hrat : ∀ t ∈ Icc a 1, 0 < B.eval (-t) ∧ B.eval t ≤ ε * B.eval (-t))
    (hr : 0 < ρ) (hrm : ρ ≤ (m:ℝ)) (hη : 0 < η) (hηL : η < log (1 / ε)) :
    μ (ε * exp η) / π^2 * (max (log (alpha (height B) ρ η * ρ / ((m:ℝ)*a))) 0)^2 ≤
      height B + ρ := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hY : 0 ≤ height B := log_nonneg ((one_le_div h0).mpr (hB 0 zero_mem_band).2)
  have hα : 0 < alpha (height B) ρ η := by
    unfold alpha
    exact lt_min (by norm_num) (by positivity)
  have hC : 0 < μ (ε * exp η) / π^2 := by
    have hk : 0 < ε * exp η := mul_pos he (exp_pos _)
    have hu : ε * exp η < 1 := by
      rw [mul_comm, ← lt_div_iff₀ he]
      exact (lt_log_iff_exp_lt (by positivity)).mp hηL
    exact div_pos ((log_pos ((lt_div_iff₀ hk).mpr (by simpa))).trans_le (hμ _ hk hu))
      (pow_pos pi_pos _)
  have hab : ∀ t ∈ band, |B.eval t| ≤ 1 := by
    intro t ht
    rw [abs_of_nonneg (hB t ht).1]
    exact (hB t ht).2
  have hJ := jensen_mass hdeg hab h0 (div_pos hr hm')
  rw [mul_div_cancel₀ _ hm'.ne'] at hJ
  exact integrate_count (rootsC_ne h0) hm hr hα ha hC.le hJ
    (positive_count hμ hsep hm hdeg hB h0 ha ha1 he he1 hrat hr hrm hη hηL)

/-- Theorem 5.5, both inequalities in (5.17). -/
theorem thermal_bound (hμ : muLog μ) (hsep : separation μ)
    (hf : PolFeasible m δ β q o) (hn : bandMax q = 1)
    (hd : 0 < δ) (hk : 0 < κ) (_hk1 : κ ≤ 1) (hp : (1+κ)*δ < 1/2) (hb : 0 < β)
    (he : 0 < η) (hl : η < cutL δ κ) (h5 : η < 5)
    (hr : 1 ≤ ρ) (hrm : ρ ≤ (m:ℝ)) :
    cutCost μ δ κ η * (thermalLog (log (β/m)) (thermalY q) δ κ η ρ)^2 ≤ thermalY q + ρ ∧
    thermalY q - log 2 ≤ log (1 / gap q) := by
  apply thermal_reduce hf hn hd hk hp hb he hl h5 hr hrm
  intro B a ε hm hdeg hB h0 ha ha1 heps heps1 hrat hr' hηL
  exact positive_bound hμ hsep hm hdeg hB h0 ha ha1 heps heps1 hrat hr' hrm he hηL

/-- Corollary 5.6, in the exponential form of (2.9), including empty sets.
No lower bound on m / log (β/m) is used. -/
theorem uniform_lower (hμ : muLog μ) (hsep : separation μ) (hcont : ContinuousOn μ (Ioo 0 1))
    (hd : 0 < δ) (hu : δ < 1/2) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      circValue m δ β ≤ exp (-((costCoeff μ δ - ε)*(log (β/m))^2)) := by
  apply uniform_reduce hμ hcont hd hu he
  intro κ η hk hk1 hp hη hL h5 m β hm hb q o hf hn
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact (thermal_bound hμ hsep hf hn hd hk hk1 hp hb hη hL h5 le_rfl hm').1

end PriceOfLocality.Lower
