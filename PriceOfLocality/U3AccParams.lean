import PriceOfLocality.U1Base
import PriceOfLocality.U3
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Exact core size and endpoint padding of (6.6)–(6.7). The argument δ of
these functions denotes the intermediate accuracy δ₀ in Theorem 6.4. -/
noncomputable section
namespace PriceOfLocality.U3
open Real

def nu (h : ℝ) : ℝ := exp (-h) / ((1-exp (-h))*(1-exp (-(2*h))))

def coreSize (h δ : ℝ) : ℕ :=
  max ⌈max (√(3*exp (-3)/δ)/2) (log (1/δ)/2)⌉₊ (1+⌈nu h⌉₊)

def margin (h δ : ℝ) : ℝ :=
  -log (U1.ripple h ^ 2) - log ((1-δ)/δ)

def padding (h δ : ℝ) : ℝ :=
  arsinh (2 / (margin h δ * (1-exp (-h))))

theorem coreSize_one (h δ : ℝ) : 1 ≤ coreSize h δ :=
  le_max_of_le_right (Nat.le_add_right _ _)

theorem coreSize_nu (h δ : ℝ) : nu h ≤ (coreSize h δ:ℝ) - 1 := by
  have hr : 1 + ⌈nu h⌉₊ ≤ coreSize h δ := le_max_right _ _
  have he : (1:ℝ) + (⌈nu h⌉₊ : ℝ) ≤ coreSize h δ := by exact_mod_cast hr
  linarith only [he, Nat.le_ceil (nu h)]

theorem coreSize_control {h δ Z : ℝ} (hd : 0 < δ) (hz : 2*(coreSize h δ:ℝ) ≤ Z) :
    max (3*exp (-3)/Z^2) (exp (-Z)) ≤ δ := by
  have hp : (1:ℝ) ≤ coreSize h δ := by exact_mod_cast coreSize_one h δ
  have hZ : 0 < Z := by linarith only [hp,hz]
  let M := max (√(3*exp (-3)/δ)/2) (log (1/δ)/2)
  have hm : ⌈M⌉₊ ≤ coreSize h δ := le_max_left _ _
  have hM : M ≤ (coreSize h δ:ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.mpr hm)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hM
  refine max_le ?_ ?_
  · have ha' := (sqrt_le_left hZ.le).mp
      (show √(3*exp (-3)/δ) ≤ Z by linarith only [hz,ha])
    rw [div_le_iff₀ hd] at ha'
    rw [div_le_iff₀ (by positivity : 0 < Z^2),mul_comm δ]
    exact ha'
  · rw [one_div,log_inv] at hb
    rw [← log_le_log_iff (exp_pos _) hd,log_exp]
    linarith only [hz,hb]

theorem margin_pos_of {h δ : ℝ} (hp : 0 < U1.ripple h) (hr : U1.delta h < δ)
    (hu : δ < 1/2) : 0 < margin h δ := by
  have hp' := sq_pos_of_pos hp
  rw [U1.delta, div_lt_iff₀ (by positivity)] at hr
  have hd : 0 < δ := pos_of_mul_pos_left (hp'.trans hr) (by positivity)
  have hl : 0 < 1-δ := by linarith
  rw [margin, sub_pos, ← log_inv]
  apply log_lt_log (div_pos hl hd)
  rw [div_lt_iff₀ hd,inv_mul_eq_div,lt_div_iff₀ hp']
  linarith only [hr]

theorem padding_spec_of {h δ : ℝ} (hh : 0 < h) (ht : 0 < margin h δ) :
    0 < padding h δ ∧
      2 / (sinh (padding h δ) * (1-exp (-h))) = margin h δ := by
  have ha : 0 < 1-exp (-h) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
  rw [padding,arsinh_pos_iff,sinh_arsinh]
  exact ⟨by positivity, by field_simp⟩

theorem tail_spacing {N : ℕ} {b D h x : ℝ} (hN : 1 ≤ N) (hh : 0 < h)
    (hx : 0 < x) (hb : x ≤ max b (2*(N:ℝ))) :
    let k := U2.tailLength N b D h
    log (x/U2.coreZ N k h) + D ≤ ((k:ℝ)+1)*h := by
  let k := U2.tailLength N b D h
  have hp := U2.coreZ_positive hN k hh
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  apply le_trans _ ((U2.tailLength_le hh).mp le_rfl)
  unfold U2.threshold
  apply add_le_add_left _ D
  exact log_le_log (div_pos hx hp) ((div_le_div_of_nonneg_right hb hp.le).trans
    (div_le_div_of_nonneg_left (hx.le.trans hb) (by positivity) (U2.coreZ_lower N k hh)))

end PriceOfLocality.U3
