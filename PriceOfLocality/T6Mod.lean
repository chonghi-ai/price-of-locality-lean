import PriceOfLocality.T6Small
import PriceOfLocality.S6Mu
import PriceOfLocality.EllLog

/-! Modulus defined by the theta quotient. Real Landen descent bounds the
normalization error uniformly as the nome tends to zero. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def thetaMod (q : ℝ) : ℝ := compMod (thetaRatio q ^ 2)

theorem thetaMod_mem {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    thetaMod q ∈ Ioo (0:ℝ) 1 :=
  compMod_mem (theta_square_mem (thetaRatio_mem hq))

theorem thetaRatio_dup {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    thetaRatio (q^2)^2 = 2 * thetaRatio q / (1 + thetaRatio q ^ 2) := by
  have a := (theta_series hq).2.2
  have b := (theta_series (theta_square_mem hq)).2.2
  have hA := theta_dup_A hq
  rw [eq_div_iff (show 1 + thetaRatio q ^ 2 ≠ 0 by positivity)]
  unfold thetaRatio
  rw [div_pow,theta_dup_B hq]
  field_simp
  linear_combination -theta4 q*hA

theorem thetaMod_double {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    thetaMod (q^2) = descend (thetaMod q) := by
  apply (sq_eq_sq₀ (thetaMod_mem (theta_square_mem hq)).1.le
    (descend_mem (thetaMod_mem hq)).1.le).mp
  unfold thetaMod descend
  rw [compMod_sq (theta_square_mem (thetaRatio_mem (theta_square_mem hq))),
    compMod_twice (theta_square_mem (thetaRatio_mem hq)),thetaRatio_dup hq]
  have hp : 0 < 1 + thetaRatio q ^ 2 := by positivity
  field_simp
  ring

theorem thetaMod_error {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hs : q ≤ 1/2) :
    |2 * mu (thetaMod q) + log q| ≤ 4 + log 32 := by
  have ht := thetaMod_mem hq
  have hu := mu_upper ht
  have hl := muLog _ ht.1 ht.2
  rw [one_div,log_inv] at hu hl
  obtain ⟨h1,h2⟩ := theta_fourth hq hs
  have he : thetaMod q ^ 2 = 1 - thetaRatio q ^ 4 := by
    rw [thetaMod,compMod_sq (theta_square_mem (thetaRatio_mem hq)), ←pow_mul]
  rw [←he] at h1 h2
  have h3 := log_le_log hq.1 h1
  have h4 := log_le_log (pow_pos ht.1 2) h2
  rw [log_mul (by norm_num) hq.1.ne', log_pow] at h4
  rw [log_pow] at h3
  norm_num at h3 h4
  rw [abs_le]
  constructor <;> linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 32)]

end PriceOfLocality.Ell
