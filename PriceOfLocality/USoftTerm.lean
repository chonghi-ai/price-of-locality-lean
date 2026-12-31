import PriceOfLocality.LT03

/-! The finite interval integral in (6.13) via a nonnegative difference
of two exponential terms. The singular series at zero is not integrated
pointwise at that endpoint. -/
noncomputable section
namespace PriceOfLocality.U3
open Real Set MeasureTheory

def laplaceTerm (n : ℕ) (x : ℝ) := exp (-x)^(n+1)/((n:ℝ)+1)

def laplaceDiff (n : ℕ) (x : ℝ) := laplaceTerm n x - laplaceTerm n (2*x)

theorem term_cont (n : ℕ) : Continuous (laplaceTerm n) := by
  unfold laplaceTerm
  fun_prop

theorem diff_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ laplaceDiff n x := by
  unfold laplaceDiff laplaceTerm
  apply sub_nonneg.mpr
  gcongr; linarith

theorem diff_sum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n => laplaceDiff n x) (log (1+exp (-x))) := by
  have hh (u : ℝ) (hu : 0 < u) :
      HasSum (fun n => laplaceTerm n u) (-log (1-exp (-u))) := by
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (exp_pos _),exp_lt_one_iff]
    linarith
  have h := (hh x hx).sub (hh (2*x) (by positivity))
  have hm : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [show 1-exp (-(2*x)) = (1-exp (-x))*(1+exp (-x)) by
        rw [show -(2*x) = -x + -x by ring, exp_add]; ring,
      log_mul hm.ne' (by positivity)] at h
  convert h using 1
  ring

theorem term_integral (n : ℕ) (R : ℝ) :
    (∫ x in (0:ℝ)..R, laplaceTerm n x) =
      (1-exp (-R)^ (n+1))/((n:ℝ)+1)^2 := by
  let d : ℝ := (n:ℝ)+1
  have hd : 0 < d := by unfold d; positivity
  have he (x : ℝ) : exp (-x)^(n+1) = exp (-(d*x)) := by
    rw [← exp_nat_mul, Nat.cast_add,Nat.cast_one, mul_neg]
  have hf (x : ℝ) : HasDerivAt (fun t : ℝ => -exp (-(d*t))/d^2) (laplaceTerm n x) x := by
    convert (((((hasDerivAt_id' x).const_mul d).neg).exp).neg.div_const (d^2)) using 1
    rw [laplaceTerm,he]
    change exp (-(d*x))/d = _
    field_simp
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    ((term_cont n).intervalIntegrable _ _),he]
  simp only [mul_zero,neg_zero,exp_zero]
  change -exp (-(d*R))/d^2 - -1/d^2 = (1-exp (-(d*R)))/d^2
  ring

theorem diff_integral_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, laplaceDiff n x) ≤
      (1/2:ℝ) * (1/((n:ℝ)+1)^2) := by
  have h := term_cont n
  have h2 : Continuous (fun x : ℝ => laplaceTerm n (2*x)) := h.comp (continuous_const.mul continuous_id)
  unfold laplaceDiff
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _)
        (h2.intervalIntegrable _ _),
      intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0),
      mul_zero,term_integral,term_integral,smul_eq_mul]
  rw [show -(2*R) = -R + -R by ring, exp_add,mul_pow]
  have hle : exp (-R)^(n+1) ≤ 1 := by
    exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (by linarith))
  have hh : 0 ≤ exp (-R)^(n+1) := by positivity
  field_simp
  nlinarith

end PriceOfLocality.U3
