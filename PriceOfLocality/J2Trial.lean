import PriceOfLocality.J2Exist
import PriceOfLocality.J2Ceil

/-! Pass from the large-range constructive estimate to a lower bound
for log(β / mθ). In particular β / mθ tends to infinity. -/
noncomputable section
namespace PriceOfLocality.J2
open Real Set Filter Topology

variable {δ θ c a : ℝ}

theorem trial_applies (hc : 0 < c) (ht : 0 < θ)
    (hr : Joint.UpperRate δ c) (ha : 0 < a) (hu : a < √(θ/c)) :
    ∀ᶠ β : ℝ in atTop, trial a β ∈ eligible δ θ β := by
  have he : 0 < θ/a^2-c := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ (by positivity),mul_comm]
    exact (lt_div_iff₀ hc).mp ((lt_sqrt ha.le).mp hu)
  have hA : 2*c < 2*c+1 := by linarith
  obtain ⟨X,hX⟩ := hr _ hA _ he
  filter_upwards [trial_eventually ha (show 0 ≤ 2*c+1 by positivity) (max 0 X)] with β hb
  obtain ⟨hb,hm,_,hbnd,hB,hx⟩ := hb
  obtain ⟨hx0,hx'⟩ := max_le_iff.mp hx
  have hb' := zero_lt_one.trans hb
  refine ⟨hm, le_trans ?_ (hX _ _ hm hb' hx' hB)⟩
  rw [rpow_def_of_pos hb', exp_le_exp, add_sub_cancel]
  have hbnd2 := pow_le_pow_left₀ hx0 hbnd 2
  have hk := mul_le_mul_of_nonneg_left hbnd2 (show 0 ≤ θ/a^2 by positivity)
  rw [mul_pow, sq_sqrt (log_pos hb).le, ← mul_assoc, div_mul_cancel₀ _ (by positivity : a^2 ≠ 0)] at hk
  linarith

theorem trial_compare (hd : 0 < δ) (hu : δ < 1/2) (hc : 0 < c) (ht : 0 < θ)
    (hr : Joint.UpperRate δ c) (ha : 0 < a) (hb : a < √(θ/c)) :
    ∀ᶠ β : ℝ in atTop, minRange δ θ β ≤ trial a β ∧
      log (β / trial a β) ≤ log (β / minRange δ θ β) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),trial_applies hc ht hr ha hb] with β hβ hm
  have h := minRange_spec hd hu ht hβ
  have hm' := h.2 hm
  have hp : 0 < (minRange δ θ β : ℝ) := Nat.cast_pos.mpr h.1.1
  have ht' : 0 < (trial a β : ℝ) := Nat.cast_pos.mpr hm.1
  have hb' := zero_lt_one.trans hβ
  exact ⟨hm',log_le_log (div_pos hb' ht')
    (div_le_div_of_nonneg_left hb'.le hp (Nat.cast_le.mpr hm'))⟩

theorem log_top (hd : 0 < δ) (hu : δ < 1/2) (hc : 0 < c) (ht : 0 < θ)
    (hr : Joint.UpperRate δ c) :
    Tendsto (fun β : ℝ => log (β / minRange δ θ β)) atTop atTop := by
  obtain ⟨a,ha,hb⟩ := exists_between (sqrt_pos.mpr (div_pos ht hc))
  apply tendsto_atTop.2
  intro X
  filter_upwards [trial_compare hd hu hc ht hr ha hb,trial_eventually ha (le_refl 0) X]
    with β hm h
  exact h.2.2.2.2.2.trans hm.2

theorem ratio_top (hd : 0 < δ) (hu : δ < 1/2) (hc : 0 < c) (ht : 0 < θ)
    (hr : Joint.UpperRate δ c) :
    Tendsto (fun β : ℝ => β / minRange δ θ β) atTop atTop := by
  refine (tendsto_exp_atTop.comp (log_top hd hu hc ht hr)).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with β hb
  have hm : 0 < (minRange δ θ β : ℝ) := Nat.cast_pos.mpr (minRange_spec hd hu ht hb).1.1
  exact exp_log (div_pos (zero_lt_one.trans hb) hm)

end PriceOfLocality.J2
