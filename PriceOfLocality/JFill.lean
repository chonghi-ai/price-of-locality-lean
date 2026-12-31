import PriceOfLocality.JFillShift

/-! Corollary 7.2 and Theorem 2.3(1). Each threshold is chosen before
the filling t, the integer range m and the inverse temperature β. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real

theorem fill_lower {δ c : ℝ} (hc : 0 < c) (l : LowerRate δ c)
    {r ε : ℝ} (hr : r < 1) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → fillValue m δ β t ≤ exp (-((c-ε)*(log (β/m))^2)) := by
  let e := min c ε / 2
  have hep : 0 < e := half_pos (lt_min hc he)
  have hec : e < c := (half_lt_self (lt_min hc he)).trans_le (min_le_left _ _)
  have heε : e < ε := (half_lt_self (lt_min hc he)).trans_le (min_le_right _ _)
  obtain ⟨X,H⟩ := l e hep
  obtain ⟨Y,S⟩ := fill_lower_shift (sub_lt_sub_left heε c) (sub_pos.mpr hec) (log (1-r)) X
  refine ⟨Y, fun t m β ht hm hb hx => ?_⟩
  have htp := ht.trans_lt hr
  have hsub := sub_pos.mpr htp
  have hs : log (β/m) + log (1-r) ≤ log (β*(1-|t|)/m) := by
    rw [fill_log_shift hb hm hsub]
    exact add_le_add_right (log_le_log (sub_pos.mpr hr) (sub_le_sub_left ht 1)) _
  obtain ⟨hx',hpow⟩ := S _ hx _ hs
  exact (filling_sandwich m δ β htp).2.trans
    ((H m _ hm (mul_pos hb hsub) hx').trans (exp_le_exp.mpr (neg_le_neg hpow)))

theorem fill_upper {δ c : ℝ} (hc : 0 < c) (u : UpperRate δ c)
    {r A ε : ℝ} (hr : r < 1) (hA : 2*c < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) →
      exp (-((c+ε)*(log (β/m))^2)) ≤ fillValue m δ β t := by
  let B := (2*c+A)/2
  have hB : 2*c < B := by unfold B; linarith only [hA]
  have hBA : B < A := by unfold B; linarith only [hA]
  have hbp : 0 < B := lt_trans (by positivity) hB
  have hep := half_pos he
  obtain ⟨X,H⟩ := u B hB _ hep
  obtain ⟨Y,S⟩ := fill_upper_shift (add_lt_add_right (half_lt_self he) c)
    (add_pos hc hep) hBA hbp (log 2)
  refine ⟨max X Y, fun t m β ht hm hb hx ha => ?_⟩
  have htp := ht.trans_lt hr
  have hp : 0 < 1+|t| := by positivity
  have hs : log (β/m) ≤ log (β*(1+|t|)/m) := by
    rw [fill_log_shift hb hm hp]
    exact le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_right (abs_nonneg _)))
  have hs' : log (β*(1+|t|)/m) ≤ log (β/m) + log 2 := by
    rw [fill_log_shift hb hm hp]
    exact add_le_add_right (log_le_log hp (by linarith only [htp])) _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  obtain ⟨hdeg,hpow⟩ := S _ h₂ _ hs hs'
  exact (exp_le_exp.mpr (neg_le_neg hpow)).trans
    ((H m _ hm (mul_pos hb hp) (h₁.trans hs) (hdeg.trans ha)).trans
      (filling_sandwich m δ β htp).1)

theorem fill_limit {δ c : ℝ} (hc : 0 < c) (l : LowerRate δ c) (u : UpperRate δ c)
    {r A ε : ℝ} (hr : r < 1) (hA : 2*c < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (t : ℝ) (m : ℕ) (β : ℝ), |t| ≤ r → 1 ≤ m → 0 < β →
      X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) → 0 < fillValue m δ β t ∧
      |log (1/fillValue m δ β t)/(log (β/m))^2 - c| ≤ ε := by
  obtain ⟨X,L⟩ := fill_lower hc l hr he
  obtain ⟨Y,U⟩ := fill_upper hc u hr hA he
  refine ⟨max 1 (max X Y), fun t m β ht hm hb hx ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  exact log_squeeze (zero_lt_one.trans_le h₁) (L t m β ht hm hb (max_le_iff.mp h₂).1)
    (U t m β ht hm hb (max_le_iff.mp h₂).2 ha)

end PriceOfLocality.Joint
