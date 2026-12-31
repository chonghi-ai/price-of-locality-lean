import PriceOfLocality.ERing

/-! Exact five-site nodes and the second divided difference at them. -/
noncomputable section
namespace PriceOfLocality.Five
open Real RingCAR

def tm : ℝ := -(1+√5)/4
def tp : ℝ := (√5-1)/4
def Node (t : ℝ) : Prop := t = tm ∨ t = tp ∨ t = 1

theorem tm_lower : -1 < tm := by
  unfold tm
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem nodes_lt : tm < tp := by
  unfold tm tp
  linarith [show 0 < √(5:ℝ) by positivity]

theorem tp_upper : tp < 1 := by
  unfold tp
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem tm_upper : tm < 1 := nodes_lt.trans tp_upper

theorem cos_zero_mode : cos (angle (0 : Fin 5)) = 1 := by simp [angle]

theorem cos_one_mode : cos (angle (1 : Fin 5)) = tp := by
  have he : angle (1:Fin 5) = 2*(π/5) := by norm_num [angle]; ring
  rw [he,cos_two_mul,cos_pi_div_five,tp]
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem cos_two_mode : cos (angle (2 : Fin 5)) = tm := by
  have he : angle (2:Fin 5) = π-π/5 := by norm_num [angle]; ring
  rw [he,cos_pi_sub,cos_pi_div_five,tm]
  ring

theorem nodes_iff {t : ℝ} : Node t ↔ ∃ i : Fin 5, cos (angle i) = t := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨2,cos_two_mode⟩
    · exact ⟨1,cos_one_mode⟩
    · exact ⟨0,cos_zero_mode⟩
  · rintro ⟨i,rfl⟩
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = reflected 2 ∨ i = reflected 1 := by
      have h₁ : reflected (1 : Fin 5) = 4 := by decide
      have h₂ : reflected (2 : Fin 5) = 3 := by decide
      rw [h₁,h₂]
      omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      simp [Node,reflected_cos,cos_zero_mode,cos_one_mode,cos_two_mode]

def den : ℝ := (tp-tm)*(1-tm)*(1-tp)

theorem den_pos : 0 < den :=
  mul_pos (mul_pos (sub_pos.mpr nodes_lt) (sub_pos.mpr tm_upper)) (sub_pos.mpr tp_upper)

def dd (F : ℝ → ℝ) : ℝ :=
  ((1-tp)*F tm - (1-tm)*F tp + (tp-tm)*F 1) / den

theorem dd_formula (F : ℝ → ℝ) :
    dd F = ((F 1 - F tp)/(1-tp) - (F tp - F tm)/(tp-tm))/(1-tm) := by
  have hu := sub_pos.mpr tm_upper
  have hv := sub_pos.mpr tp_upper
  have hw := sub_pos.mpr nodes_lt
  unfold dd den
  field_simp
  ring

def g (β t : ℝ) : ℝ := exp (-2*β*t)
def phi (β : ℝ) : ℝ := dd (fun t => (1+t) * g β t)
def psi (β : ℝ) : ℝ := dd (fun t => (1-t) * g β t)

theorem g_strict {β : ℝ} (hb : 0 < β) : StrictAnti (g β) := by
  intro x y hxy
  exact exp_lt_exp.mpr (mul_lt_mul_of_neg_left hxy (by linarith))

theorem psi_pos {β : ℝ} (hb : 0 < β) : 0 < psi β := by
  have he : psi β = (g β tm - g β tp)/(tp-tm) := by
    have hu := sub_pos.mpr tm_upper
    have hv := sub_pos.mpr tp_upper
    have hw := sub_pos.mpr nodes_lt
    unfold psi dd den
    field_simp
    ring
  rw [he]
  exact div_pos (sub_pos.mpr (g_strict hb nodes_lt)) (sub_pos.mpr nodes_lt)

end PriceOfLocality.Five
