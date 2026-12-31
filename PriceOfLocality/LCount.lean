import PriceOfLocality.LMoment
import PriceOfLocality.LFar
import PriceOfLocality.LPositiveCount
/-! Assembling Lemma 5.3 and the counting conclusion of Theorem 5.4. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Set Real

theorem far_ratio_eq {B : ℝ[X]} {R t : ℝ} (h0 : 0 < B.eval 0) (ht : |t| < R) :
    |(farPoly B R).eval t / (farPoly B R).eval (-t)| =
      ‖factors (far (rootsC B) R) t‖ / ‖factors (far (rootsC B) R) (-(t:ℂ))‖ := by
  have ht' : |-t| < R := by rwa [abs_neg]
  rw [abs_of_pos (div_pos (farPoly_positive h0 ht) (farPoly_positive h0 ht')),
    farPoly_as_norm h0 ht,farPoly_as_norm h0 ht',Complex.ofReal_neg,mul_div_mul_left _ _ h0.ne']

theorem far_bound {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) (h0 : 0 < B.eval 0)
    {R τ t : ℝ} (hR : 0 < R) (hτ : τ ≤ R/2) (ht : |t| ≤ τ) :
    |log (|(farPoly B R).eval t / (farPoly B R).eval (-t)|)| ≤
      2*τ*‖((far (rootsC B) R).map (fun z => z⁻¹)).sum‖ +
        (8/9)*τ^3*(height B/R^3 + 3*exp 1*m/(2*R^2)) := by
  rw [far_ratio_eq h0 (by linarith : |t| < R)]
  exact far_estimate (jensen_count hm hb h0) hR hτ ht

theorem far_control {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) (h0 : 0 < B.eval 0)
    {ρ η R t : ℝ} (hr : 0 < ρ) (hrm : ρ ≤ (m:ℝ)) (hη : 0 < η)
    (hR : 0 < R) (hRm : R ≤ ρ/m) (ht : |t| ≤ alpha (height B) ρ η * R) :
    |log (|(farPoly B R).eval t / (farPoly B R).eval (-t)|)| ≤ η := by
  have hY : 0 ≤ height B := log_nonneg ((one_le_div h0).mpr
    ((le_abs_self _).trans (hb 0 zero_mem_band)))
  have hlt := ht.trans_lt (mul_lt_of_lt_one_left hR
    ((far_alpha_bounds hY hr hη).2.1.trans_lt (by norm_num)))
  rw [far_ratio_eq h0 hlt]
  have hc := first_bound hm hb h0 hR
  exact far_symmetry (jensen_count hm hb h0) (hc.1.trans hc.2) hY hr hrm hη hR hRm ht

theorem positive_count {μ : ℝ → ℝ} {B : ℝ[X]} {m : ℕ} {ε a ρ η : ℝ}
    (hμ : muLog μ) (hsep : separation μ) (hm : 1 ≤ m) (hdeg : B.natDegree ≤ m)
    (hB : ∀ t ∈ band, 0 ≤ B.eval t ∧ B.eval t ≤ 1) (h0 : 0 < B.eval 0)
    (ha : 0 < a) (ha1 : a < 1) (he : 0 < ε) (he1 : ε < 1)
    (hrat : ∀ t ∈ Icc a 1, 0 < B.eval (-t) ∧ B.eval t ≤ ε * B.eval (-t))
    (hr : 0 < ρ) (hrm : ρ ≤ (m:ℝ)) (hη : 0 < η) (hηL : η < log (1 / ε))
    (R : ℝ) (hR : 0 < R) (hRm : R ≤ ρ / (m:ℝ)) :
    2 * (μ (ε * exp η) / π^2) * max (log (alpha (height B) ρ η * R / a)) 0 ≤
      (count (rootsC B) R : ℝ) := by
  apply positive_count_core hμ hsep hm hdeg hB h0 ha ha1 he he1 hrat hr hrm hη hηL R hR hRm
  intro t ht
  have hY : 0 ≤ height B := log_nonneg ((one_le_div h0).mpr (hB 0 zero_mem_band).2)
  have hlt := ht.trans_lt (mul_lt_of_lt_one_left hR
    ((far_alpha_bounds hY hr hη).2.1.trans_lt (by norm_num)))
  rw [← far_ratio_eq h0 hlt]
  apply far_control hdeg _ h0 hr hrm hη hR hRm ht
  intro x hx
  rw [abs_of_nonneg (hB x hx).1]
  exact (hB x hx).2

end PriceOfLocality.Lower
