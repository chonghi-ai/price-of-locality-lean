import PriceOfLocality.U3ExactMid

/-! The two finite integrals producing π²/(3h) in (6.13). -/
noncomputable section
namespace PriceOfLocality.U3
open Real Finset intervalIntegral

variable (hi : ∀ R : ℝ, 0 ≤ R → (∫ x in (0:ℝ)..R, log (1 + exp (-x))) ≤ π^2/12)
include hi

theorem logWeight_integral (a : ℝ) {Y : ℝ} (hy : 0 ≤ Y) :
    (∫ t in a..Y, logWeight t) ≤ Y^2/2 + π^2/6 := by
  have hleft : (∫ t in a..(0:ℝ), logWeight t) ≤ π^2/12 := by
    rcases le_total a 0 with h|h
    · have hb : (∫ x in (0:ℝ)..-a, logWeight (-x)) ≤ π^2/12 := hi _ (neg_nonneg.mpr h)
      rwa [integral_comp_neg,neg_zero,neg_neg] at hb
    · rw [integral_symm]
      exact (neg_nonpos.mpr (integral_nonneg h (fun t _ => logWeight_nonneg t))).trans
        (by positivity)
  have hr : (∫ t in (0:ℝ)..Y, logWeight t) =
      Y^2/2 + ∫ t in (0:ℝ)..Y, logWeight (-t) := by
    have hf : Continuous (fun t => logWeight (-t)) :=
      logWeight_continuous.comp continuous_id.neg
    have he : logWeight = (fun t => t + logWeight (-t)) := funext logWeight_add
    conv_lhs => rw [he]
    rw [integral_add (f:=fun t : ℝ => t) (continuous_id.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    simp [integral_id]
  have hu : (∫ x in (0:ℝ)..Y, logWeight (-x)) ≤ π^2/12 := hi Y hy
  rw [← integral_add_adjacent_intervals (logWeight_continuous.intervalIntegrable a 0)
    (logWeight_continuous.intervalIntegrable 0 Y), hr]
  linarith only [hleft,hu]

theorem logWeight_sum {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (k : ℕ) :
    2 * (∑ j ∈ range (k+1), logWeight (L-(j:ℝ)*h)) ≤
      (1/h)*(L+h/2)^2 + π^2/(3*h) := by
  have hb := (logWeight_grid L hh (k+1)).trans
    (logWeight_integral hi _ (by positivity))
  rw [show (1/h)*(L+h/2)^2 + π^2/(3*h) =
    2 * ((L+h/2)^2/2 + π^2/6) / h by field_simp; ring]
  rw [le_div_iff₀ hh]
  linarith only [hb]

end PriceOfLocality.U3
