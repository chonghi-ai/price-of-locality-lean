import PriceOfLocality.T6Mod

/-! The normalization is fixed by repeated squaring of the nome. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set Topology Filter

theorem theta_qpow_mem {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    q^(2^n : ℕ) ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos hq.1 _,pow_lt_one₀ hq.1.le hq.2 (by positivity)⟩

theorem thetaMod_iterate {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    mu (thetaMod (q^(2^n : ℕ))) = (2:ℝ)^n * mu (thetaMod q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul,thetaMod_double (theta_qpow_mem hq n),
      mu_double (thetaMod_mem (theta_qpow_mem hq n)),ih,pow_succ]
    ring

theorem thetaMod_log {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    2 * mu (thetaMod q) + log q = 0 := by
  have ht : Tendsto (fun n : ℕ => q^(2^n : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  by_contra hn
  have ha := abs_pos.mpr hn
  have hu := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))
  obtain ⟨n, hs, hu'⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (hu.eventually (eventually_gt_atTop ((4+log 32)/|2*mu (thetaMod q)+log q|)))).exists
  have hb := thetaMod_error (theta_qpow_mem hq n) hs.le
  rw [thetaMod_iterate hq,log_pow] at hb
  push_cast at hb
  apply ((div_lt_iff₀ ha).mp hu').not_ge
  rw [← abs_of_pos (show 0 < (2:ℝ)^n by positivity),←abs_mul]
  convert hb using 2
  ring

theorem thetaNome_proved : thetaNome := by
  intro k hk
  have hq : exp (-2 * mu k) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith [mu_pos hk])⟩
  have h := thetaMod_log hq
  rw [log_exp] at h
  have he : thetaMod (exp (-2 * mu k)) = k :=
    mu_strictAnti.injOn (thetaMod_mem hq) hk (by linarith)
  exact (compMod_twice (theta_square_mem (thetaRatio_mem hq))).symm.trans
    (congrArg compMod he)

end PriceOfLocality.Ell
