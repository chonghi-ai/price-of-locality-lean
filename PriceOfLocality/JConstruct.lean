import PriceOfLocality.JBranch
import PriceOfLocality.JWindow

/-! Fixed base family construction, before identification of the coefficient.
Both branches keep the actual pairs and the gap inequalities. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Polynomial

theorem assemble {δ β c x : ℝ} {m : ℕ} {q o : ℝ[X]} (h : PolFeasible m δ β q o)
    (he : exp (-(c*x^2)) ≤ gap q) :
    ∃ r p : ℝ[X], PolFeasible m δ β r p ∧
      CircFeasible m δ β (gainRate r p) (lossRate r p) ∧
      circGap (gainRate r p) (lossRate r p) = gap r ∧ exp (-(c*x^2)) ≤ gap r :=
  ⟨q,o,h,h.toCirc,h.lift_extrema.2.2,he⟩

theorem gap_of_log {q : ℝ[X]} {F x : ℝ} (hq : ∀ t ∈ band, 0 < q.eval t)
    (h : log (1/gap q) ≤ F*x^2) : exp (-(F*x^2)) ≤ gap q := by
  obtain ⟨hp,_,hm⟩ := extrema_pos hq
  have hg : 0 < gap q := div_pos hp hm
  rw [one_div,log_inv] at h
  exact (le_log_iff_exp_le hg).mp (by linarith)

theorem build_at_scale {δ₀ δ h A F K : ℝ} (hd : δ₀ < δ) (hh : 0 < h)
    (ha : 2/h < A) (hf : 1/h < F) (hk : 0 < K)
    (base : ∀ b : ℝ, 1 ≤ b → ∃ (n : ℕ) (q o : ℝ[X]), PolFeasible n δ₀ b q o ∧
      (n:ℝ) ≤ (2/h)*log b + K ∧ log (1 / gap q) ≤ (1/h)*(log b)^2 + K*(1+log b)) :
    Construct δ F A := by
  let C := 2*A+2
  have ha0 : 0 < A := lt_trans (by positivity) ha
  have hc : 1 ≤ C := by unfold C; linarith
  have hca : 2*A ≤ C := by unfold C; linarith
  have hc0 := zero_lt_one.trans_le hc
  obtain ⟨X,H⟩ := uniform_budget (by positivity) (by positivity) ha hf hk
    (show 0 < 3*π*C/2 by positivity)
  obtain ⟨Y,Hδ⟩ := error_margin hd
  refine ⟨max X Y, fun m β hm hb hx ham => ?_⟩
  let x := log (β/m)
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have he : exp x = β/m := exp_log (div_pos hb hm0)
  obtain ⟨hx1,hgood⟩ := H x (max_le_iff.mp hx).1
  have hx0 := zero_lt_one.trans_le hx1
  rcases le_or_gt (m:ℝ) (C*x) with hsmall | hlarge
  · obtain ⟨hb1,hb2⟩ := direct_choice hx1 hm hc he hsmall
    obtain ⟨n,q,o,hp,hn,hg⟩ := base β hb1
    obtain ⟨hdg,hcost⟩ := hgood β hb1 hb2
    have hn' : n ≤ m := by exact_mod_cast hn.trans (hdg.trans ham)
    exact assemble (hp.weaken hn' hd.le) (gap_of_log hp.positive (hg.trans hcost))
  · let J := oddOrder (m/(C*x))
    let b := π*β/(2*J)
    obtain ⟨ho,hj,hb1,hb2,herr⟩ :=
      scaled_choice hx1 hm hc hb he hlarge (Hδ x (max_le_iff.mp hx).2)
    obtain ⟨n,q,o,hp,hn,hg⟩ := base b hb1
    obtain ⟨hdg,hcost⟩ := hgood b hb1 hb2
    have hn' := degree_after_trade hx0 hca hj (hn.trans hdg)
    obtain ⟨hp',hgg⟩ := trade_scale ho hb hp
    exact assemble (hp'.weaken hn' herr.le) ((gap_of_log hp.positive (hg.trans hcost)).trans hgg)

end PriceOfLocality.Joint
