import PriceOfLocality.S6Transfer
import PriceOfLocality.S6Weak

/-! Iterate at the level of bounds. After the n-th step each normalized
logarithm admits the lower estimate max 0 (μ(s)-2/2^n). -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set Lower Filter Topology

def estimate (n : ℕ) (s : ℝ) := max 0 (mu s-2/(2:ℝ)^n)

theorem estimate_step {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    estimate n (descend s) = 2*estimate (n+1) s := by
  rw [estimate,estimate,mu_double hs,mul_max_of_nonneg _ _ two_pos.le,mul_zero,pow_succ]
  congr 1
  ring

theorem estimate_zero {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    estimate 0 s ≤ log (1/s) := by
  rw [estimate,pow_zero,div_one]
  exact max_le (log_pos ((one_lt_div hs.1).mpr hs.2)).le (by linarith [mu_upper hs])

theorem estimate_limit {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => estimate n s) atTop (𝓝 (mu s)) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h' := (tendsto_const_nhds (x := (0:ℝ))).max ((tendsto_const_nhds (x := mu s)).sub h)
  rwa [sub_zero,max_eq_right (Ell.mu_pos hs).le] at h'

theorem separation_iterate {r v : ℝ} {H : Multiset ℝ} (n : ℕ)
    (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hH : ∀ z ∈ H, 0 < z) (he : ∀ t ∈ Icc r 1, realRatio H t ≤ v) :
    estimate n r * estimate n v ≤ (H.card:ℝ)*π^2 := by
  induction n generalizing H r v with
  | zero =>
    exact (mul_le_mul (estimate_zero hr) (estimate_zero hv) (le_max_left _ _)
      (log_pos ((one_lt_div hr.1).mpr hr.2)).le).trans (weak_separation hH hr he)
  | succ n ih =>
    obtain ⟨H',hh,_,hc,hb⟩ := simultaneous_step hr hv hH he
    have hi := ih (descend_mem hr) (descend_mem hv) hh hb
    rw [estimate_step hr, estimate_step hv] at hi
    have hc' : (H'.card:ℝ) ≤ 4*(H.card:ℝ) := by exact_mod_cast hc
    linarith only [hi,mul_le_mul_of_nonneg_right hc' (sq_nonneg π)]

theorem separation_unit {r v : ℝ} {H : Multiset ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (hH : ∀ z ∈ H, 0 < z) (he : ∀ t ∈ Icc r 1, realRatio H t ≤ v) :
    mu r * mu v ≤ (H.card:ℝ)*π^2 :=
  le_of_tendsto ((estimate_limit hr).mul (estimate_limit hv))
    (Eventually.of_forall fun n => separation_iterate n hr hv hH he)

end PriceOfLocality.Ell
