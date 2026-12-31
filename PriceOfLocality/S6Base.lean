import PriceOfLocality.EllLog

/-! Descending modulus, elementary monotonicity and domain checks. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

def descend (s : ℝ) := (1-compMod s)/(1+compMod s)

variable {s t : ℝ}

theorem descend_mem (hs : s ∈ Ioo (0:ℝ) 1) : descend s ∈ Ioo (0:ℝ) 1 := by
  have hp := (compMod_mem hs).1
  exact ⟨div_pos (sub_pos.mpr (compMod_mem hs).2) (by positivity),
    (div_lt_one (by positivity : 0 < 1+compMod s)).mpr (by linarith)⟩

theorem descend_sq (hs : s ∈ Ioo (0:ℝ) 1) :
    s^2 * (1+descend s)^2 = 4*descend s := by
  have hp := (compMod_mem hs).1
  unfold descend
  field_simp
  nlinarith [compMod_sq hs]

theorem descend_comp (hs : s ∈ Ioo (0:ℝ) 1) :
    descend (compMod (descend s)) = compMod s := by
  have hp := (compMod_mem hs).1
  have hu := (descend_mem hs).1
  rw [descend, compMod_twice (descend_mem hs)]
  change (1-descend s)/(1+descend s) = _
  rw [div_eq_iff (by positivity : 1+descend s ≠ 0)]
  unfold descend
  field_simp
  ring

theorem K_increasing : StrictMonoOn K (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have hs := sq_lt_sq' (by linarith [ha.1] : -b < a) hab
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (half_pos pi_pos) (integrand_cont ha).continuousOn (integrand_cont hb).continuousOn
  · intro t _
    exact one_div_le_one_div_of_le (root_pos hb t)
      (sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hs.le (sq_nonneg _)) _))
  · refine ⟨π/2, right_mem_Icc.mpr (half_pos pi_pos).le,
      one_div_lt_one_div_of_lt (root_pos hb _) ?_⟩
    have hh := Real.sqrt_pos.mp (root_pos hb (π/2))
    apply Real.sqrt_lt_sqrt hh.le
    simpa using sub_lt_sub_left hs (1:ℝ)

theorem mu_strictAnti : StrictAntiOn mu (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  have hs : compMod b < compMod a := by
    apply (sq_lt_sq₀ (compMod_mem hb).1.le (compMod_mem ha).1.le).mp
    rw [compMod_sq ha,compMod_sq hb]
    exact sub_lt_sub_left (sq_lt_sq' (by linarith [ha.1]) hab) _
  have hi := K_increasing ha hb hab
  have hj := K_increasing (compMod_mem hb) (compMod_mem ha) hs
  exact div_lt_div₀ (mul_lt_mul_of_pos_left hj pi_pos)
    (mul_le_mul_of_nonneg_left hi.le (by norm_num))
    (mul_nonneg pi_pos.le (K_pos (compMod_mem ha)).le)
    (mul_pos two_pos (K_pos ha))

theorem K_ge_half (hs : s ∈ Ioo (0:ℝ) 1) : π/2 ≤ K s := by
  calc
    _ = ∫ _ in (0:ℝ)..π/2, (1:ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    _ ≤ K s := by
      apply intervalIntegral.integral_mono_on (half_pos pi_pos).le
        (continuous_const.intervalIntegrable _ _) ((integrand_cont hs).intervalIntegrable _ _)
      intro x _
      apply (le_div_iff₀ (root_pos hs x)).mpr
      rw [one_mul]
      simpa using (sqrt_le_sqrt (sub_le_self (1:ℝ)
        (mul_nonneg (sq_nonneg s) (sq_nonneg (sin x)))))

end PriceOfLocality.Ell
