import PriceOfLocality.JRates

/-! Uniform bounded shifts of log(β/m) for interior fillings. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Filter Topology

theorem fill_log_shift {β s : ℝ} {m : ℕ} (hb : 0 < β) (hm : 1 ≤ m) (hs : 0 < s) :
    log (β*s/m) = log (β/m) + log s := by
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [mul_div_right_comm,log_mul (div_pos hb hmp).ne' hs.ne']

theorem fill_ratio (b : ℝ) :
    Tendsto (fun x : ℝ => (x+b)/x) atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => 1 + b/x) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop b).const_add (1:ℝ)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [add_div,div_self hx.ne']

theorem fill_lower_shift {a d : ℝ} (had : a < d) (hd : 0 < d) (b X : ℝ) :
    ∃ Y : ℝ, ∀ x : ℝ, Y ≤ x → ∀ y : ℝ, x+b ≤ y → X ≤ y ∧ a*x^2 ≤ d*y^2 := by
  have hr : Tendsto (fun x : ℝ => d*((x+b)/x)^2) atTop (𝓝 d) := by
    simpa using ((fill_ratio b).pow 2).const_mul d
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (max X 0 - b),
    hr.eventually_const_lt had] with x hx h₁ h₂
  intro y hy
  obtain ⟨hl,hp⟩ := max_le_iff.mp (sub_le_iff_le_add.mp h₁)
  refine ⟨hl.trans hy,?_⟩
  have hc := mul_le_mul_of_nonneg_right h₂.le (sq_nonneg x)
  rw [mul_assoc,div_pow,div_mul_cancel₀ _ (by positivity : x^2 ≠ 0)] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hy 2) hd.le)

theorem fill_upper_shift {a d A B : ℝ} (had : a < d) (ha : 0 < a) (hBA : B < A)
    (hb : 0 < B) (b : ℝ) :
    ∃ Y : ℝ, ∀ x : ℝ, Y ≤ x → ∀ y : ℝ, x ≤ y → y ≤ x+b →
      B*y ≤ A*x ∧ a*y^2 ≤ d*x^2 := by
  have hr : Tendsto (fun x : ℝ => a*((x+b)/x)^2) atTop (𝓝 a) := by
    simpa using ((fill_ratio b).pow 2).const_mul a
  have hs : Tendsto (fun x : ℝ => B*((x+b)/x)) atTop (𝓝 B) := by
    simpa using (fill_ratio b).const_mul B
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop (0:ℝ),hs.eventually_lt_const hBA,
    hr.eventually_lt_const had] with x hx h₁ h₂
  intro y hy hy'
  have hm := mul_le_mul_of_nonneg_right h₁.le hx.le
  have hc := mul_le_mul_of_nonneg_right h₂.le (sq_nonneg x)
  rw [mul_assoc,div_mul_cancel₀ _ hx.ne'] at hm
  rw [mul_assoc,div_pow,div_mul_cancel₀ _ (by positivity : x^2 ≠ 0)] at hc
  exact ⟨(mul_le_mul_of_nonneg_left hy' hb.le).trans hm,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.le.trans hy) hy' 2) ha.le).trans hc⟩

end PriceOfLocality.Joint
