import PriceOfLocality.U3FiniteBound

/-! The integral of the logarithmic kernel on a finite ray is at most π²/4.
It splits into two nonnegative Laplace series with separately known masses. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set MeasureTheory U3 U1

theorem hard_ray {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable (fun x => -log (1-exp (-x))) volume 0 R ∧
    (∫ x in (0:ℝ)..R, -log (1-exp (-x))) ≤ π^2/6 := by
  have hs : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^2) (π^2/6) := by
    simpa using ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two)
  have hn (n : ℕ) : (∫ x in Ioc 0 R, ‖laplaceTerm n x‖) =
      ∫ x in Ioc 0 R, laplaceTerm n x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    exact Real.norm_of_nonneg (by unfold laplaceTerm; positivity)
  have hb (n : ℕ) : (∫ x in Ioc 0 R, laplaceTerm n x) ≤ 1/((n:ℝ)+1)^2 := by
    rw [← intervalIntegral.integral_of_le hR.le,term_integral]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have hp (n : ℕ) : 0 ≤ (∫ x in Ioc 0 R, ‖laplaceTerm n x‖) :=
    integral_nonneg fun _ => norm_nonneg _
  have hf : Summable (fun n : ℕ => ∫ x in Ioc 0 R, ‖laplaceTerm n x‖) :=
    Summable.of_nonneg_of_le hp (fun n => (hn n).le.trans (hb n)) hs.summable
  have hi := integral_tsum_of_summable_integral_norm (F := laplaceTerm)
    (fun n => (term_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hf
  have ht : Summable (fun n : ℕ => ∫ x in Ioc 0 R, laplaceTerm n x) := hf.congr hn
  have he : (∫ x in Ioc 0 R, -log (1-exp (-x))) =
      ∑' n : ℕ, ∫ x in Ioc 0 R, laplaceTerm n x := by
    rw [hi]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have hh : HasSum (fun n => laplaceTerm n x) (-log (1-exp (-x))) := by
      apply Real.hasSum_pow_div_log_of_abs_lt_one
      rw [abs_of_pos (exp_pos _),exp_lt_one_iff]
      linarith [hx.1]
    exact hh.tsum_eq.symm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le,intervalIntegral.integral_of_le hR.le,he]
  refine ⟨?_, (ht.tsum_le_tsum hb hs.summable).trans hs.tsum_eq.le⟩
  have hpos : 0 < ∑' n : ℕ, ∫ x in Ioc 0 R, laplaceTerm n x := by
    apply ht.tsum_pos (fun n => (hp n).trans_eq (hn n)) 0
    rw [←intervalIntegral.integral_of_le hR.le,term_integral]
    simpa using sub_pos.mpr (show exp (-R) < 1 by rw [exp_lt_one_iff]; linarith)
  by_contra h
  exact hpos.ne' (he.symm.trans (integral_undef h))

theorem kernel_ray_mass {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable kernel volume 0 R ∧ (∫ x in (0:ℝ)..R, kernel x) ≤ π^2/4 := by
  obtain ⟨hh,he⟩ := hard_ray hR
  have hc : Continuous (fun x : ℝ => log (1+exp (-x))) :=
    Continuous.log (by fun_prop) fun x => by positivity
  have hk : EqOn kernel (fun x => log (1+exp (-x)) + -log (1-exp (-x))) (Ioc 0 R) := by
    intro x hx
    have hp : 0 < 1-exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith [hx.1]))
    rw [kernel,node,log_div hp.ne' (by positivity)]
    ring
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    have hd := ((hc.intervalIntegrable 0 R).add hh).1
    exact hd.congr_fun hk.symm measurableSet_Ioc
  · have hx : (∫ x in (0:ℝ)..R, kernel x) =
        ∫ x in (0:ℝ)..R, log (1+exp (-x)) + -log (1-exp (-x)) := by
      rw [intervalIntegral.integral_of_le hR.le,intervalIntegral.integral_of_le hR.le]
      exact setIntegral_congr_fun measurableSet_Ioc hk
    rw [hx,intervalIntegral.integral_add (hc.intervalIntegrable _ _) hh]
    linarith only [he, soft_integral R hR.le]

end PriceOfLocality.Ell
