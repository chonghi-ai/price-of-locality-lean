import PriceOfLocality.USoftTerm

/-! Summing the positive Laplace differences on (0,R] only requires Basel. -/
noncomputable section
namespace PriceOfLocality.U3
open Real Set MeasureTheory

theorem diff_integrable (n : ℕ) (R : ℝ) :
    IntegrableOn (laplaceDiff n) (Ioc 0 R) := by
  have h := term_cont n
  have h2 : Continuous (fun x : ℝ => laplaceTerm n (2*x)) :=
    h.comp (continuous_const.mul continuous_id)
  exact (h.sub h2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem soft_bound_of_basel
    (hz : HasSum (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) (π^2/6)) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, log (1+exp (-x))) ≤ π^2/12 := by
  have hs : HasSum (fun n : ℕ => (1/2:ℝ) * (1/((n:ℝ)+1)^2)) (π^2/12) := by
    have h := ((hasSum_nat_add_iff' 1).mpr hz).mul_left (1/2:ℝ)
    simp only [Finset.sum_range_one,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,div_zero,sub_zero,Nat.cast_add,Nat.cast_one] at h
    convert h using 1
    ring
  have hn (n : ℕ) : (∫ x in Ioc 0 R, ‖laplaceDiff n x‖) =
      ∫ x in Ioc 0 R, laplaceDiff n x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact Real.norm_of_nonneg (diff_nonneg n hx.1.le)
  have hb (n : ℕ) : (∫ x in Ioc 0 R, laplaceDiff n x) ≤ (1/2:ℝ) * (1/((n:ℝ)+1)^2) := by
    rw [← intervalIntegral.integral_of_le hR]
    exact diff_integral_le n hR
  have hp (n : ℕ) : 0 ≤ (∫ x in Ioc 0 R, ‖laplaceDiff n x‖) :=
    integral_nonneg fun _ => norm_nonneg _
  have hf : Summable (fun n : ℕ => ∫ x in Ioc 0 R, ‖laplaceDiff n x‖) :=
    Summable.of_nonneg_of_le hp (fun n => (hn n).le.trans (hb n)) hs.summable
  have hi := integral_tsum_of_summable_integral_norm (fun n => diff_integrable n R) hf
  have ht : Summable (fun n : ℕ => ∫ x in Ioc 0 R, laplaceDiff n x) :=
    hf.congr hn
  rw [intervalIntegral.integral_of_le hR]
  calc
    _ = ∫ x in Ioc 0 R, ∑' n, laplaceDiff n x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx => (diff_sum hx.1).tsum_eq.symm
    _ = ∑' n, ∫ x in Ioc 0 R, laplaceDiff n x := hi.symm
    _ ≤ ∑' n : ℕ, (1/2:ℝ)*(1/((n:ℝ)+1)^2) := ht.tsum_le_tsum hb hs.summable
    _ = π^2/12 := hs.tsum_eq

end PriceOfLocality.U3
