import PriceOfLocality.JRates

/-! Rounding the candidate range in the proof of (2.11). The logarithmic
loss is between 0 and log 2 once the unrounded candidate exceeds 1. -/
noncomputable section
namespace PriceOfLocality.J2
open Real Set Filter Topology

def trial (a β : ℝ) : ℕ := ⌈β * exp (-(a * √(log β)))⌉₊

theorem sqrtLog_top : Tendsto (fun β : ℝ => √(log β)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_log_atTop

theorem trial_bounds {β A a : ℝ} (hb : 1 < β) (ha : 0 < a) (hA : 0 ≤ A)
    (hx : a+A*a ≤ √(log β)) :
    1 ≤ trial a β ∧
    a * √(log β) - log 2 ≤ log (β / trial a β) ∧
    log (β / trial a β) ≤ a * √(log β) ∧
    A * log (β / trial a β) ≤ (trial a β : ℝ) := by
  have hb' := zero_lt_one.trans hb
  let s := √(log β)
  let r := β * exp (-(a*s))
  have hs : 0 < s := sqrt_pos.mpr (log_pos hb)
  have hs2 : s^2 = log β := sq_sqrt (log_pos hb).le
  have hr : 0 < r := mul_pos hb' (exp_pos _)
  have hr' : A*(a*s)+1 ≤ r := by
    have hh := mul_le_mul_of_nonneg_right hx hs.le
    change (a+A*a)*s ≤ s*s at hh
    calc
      A*(a*s)+1 ≤ log β - a*s + 1 := by nlinarith only [hh,hs2]
      _ ≤ exp (log β - a*s) := add_one_le_exp _
      _ = r := by rw [sub_eq_add_neg,exp_add,exp_log hb']
  have h1 : 1 ≤ r := by linarith [mul_nonneg hA (mul_pos ha hs).le]
  have hm : 1 ≤ trial a β := Nat.ceil_pos.mpr hr
  have hlow : r ≤ (trial a β : ℝ) := Nat.le_ceil _
  have hhigh : (trial a β : ℝ) ≤ 2*r :=
    (Nat.ceil_lt_add_one hr.le).le.trans (by linarith)
  have hpos := hr.trans_le hlow
  have hh := log_le_log hpos hhigh
  rw [log_mul two_ne_zero hr.ne'] at hh
  have hlog : log r = log β - a*s := by
    unfold r
    rw [log_mul hb'.ne' (exp_pos _).ne', log_exp, sub_eq_add_neg]
  have hdiv := log_div hb'.ne' hpos.ne'
  have hx' : log (β/trial a β) ≤ a*s := by
    rw [hdiv]
    linarith [log_le_log hr hlow]
  refine ⟨hm,?_,hx', (mul_le_mul_of_nonneg_left hx' hA).trans ?_⟩
  · change a*s - log 2 ≤ _
    rw [hdiv]
    linarith
  · linarith

theorem trial_eventually {A a : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (X : ℝ) :
    ∀ᶠ β : ℝ in atTop, 1 < β ∧ 1 ≤ trial a β ∧
      a * √(log β) - log 2 ≤ log (β / trial a β) ∧
      log (β / trial a β) ≤ a * √(log β) ∧
      A * log (β / trial a β) ≤ (trial a β : ℝ) ∧ X ≤ log (β / trial a β) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),sqrtLog_top.eventually_ge_atTop (a+A*a),
    (sqrtLog_top.const_mul_atTop ha).eventually_ge_atTop (X+log 2)] with β hb hx h
  obtain ⟨hm,hl,hu,hA'⟩ := trial_bounds hb ha hA hx
  exact ⟨hb,hm,hl,hu,hA',le_trans (by linarith) hl⟩

theorem trial_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun β : ℝ => log (β / trial a β) / √(log β)) atTop (𝓝 a) := by
  have h : Tendsto (fun β : ℝ => a - log 2 / √(log β)) atTop (𝓝 a) := by
    simpa using (sqrtLog_top.const_div_atTop (log 2)).const_sub a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [trial_eventually ha (le_refl 0) 0] with β hb
    obtain ⟨hb,_,hl,_⟩ := hb
    have hs := sqrt_pos.mpr (log_pos hb)
    change a - log 2 / √(log β) ≤ _
    rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    exact hl
  · filter_upwards [trial_eventually ha (le_refl 0) 0] with β hb
    exact (div_le_iff₀ (sqrt_pos.mpr (log_pos hb.1))).mpr hb.2.2.2.1

end PriceOfLocality.J2
