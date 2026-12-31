import PriceOfLocality.D1Affine

/-! Proposition 7.1. Both inequalities are at fixed parameters on the full circle. -/
noncomputable section
namespace PriceOfLocality
open Set Polynomial

variable {m : ℕ} {δ β c : ℝ} {u v : ℝ → ℝ}

theorem CircFeasible.move_filling (h : CircFeasible m δ (β * (1 + |c|)) u v) :
    ∃ u' v', FillFeasible m δ β c u' v' ∧ circGap u v ≤ circGap u' v' :=
  (shiftFromHalf_map β c).transfer (fillFeasible_zero_iff.2 h)

theorem FillFeasible.move_to_half (h : FillFeasible m δ β c u v) (hc : |c| < 1) :
    ∃ u' v', CircFeasible m δ (β * (1 - |c|)) u' v' ∧ circGap u v ≤ circGap u' v' := by
  obtain ⟨u',v',hf,hg⟩ := (shiftToHalf_map β hc).transfer h
  exact ⟨u',v',fillFeasible_zero_iff.1 hf,hg⟩

/-- Equation (7.1). The affine proof works for all m, δ and β. -/
theorem filling_sandwich (m : ℕ) (δ β : ℝ) {c : ℝ} (hc : |c| < 1) :
    circValue m δ (β * (1 + |c|)) ≤ fillValue m δ β c ∧
    fillValue m δ β c ≤ circValue m δ (β * (1 - |c|)) := by
  have hl := (shiftFromHalf_map β c).value_le m δ
  have hu := (shiftToHalf_map β hc).value_le m δ
  rw [fillValue_zero_level] at hl hu
  exact ⟨hl,hu⟩

/-- At a noncentral Fermi level the lifted rates need not satisfy
the particle-hole relation v(0) = u(π). -/
theorem filling_witness :
    ∃ u v, FillFeasible 2 (1/4) (2/3) (1/2) u v ∧
      1/2 ≤ circGap u v ∧ u Real.pi = 3/4 ∧ v 0 = 13/36 ∧ v 0 ≠ u Real.pi := by
  obtain ⟨hw,_,hM,hG⟩ := witness_full_circle
  obtain ⟨a,b,ha,hb,ea,eb,hs⟩ := (fillFeasible_zero_iff.2 hw).reflect
  have hmap := shiftFromHalf_map (2/3) (1/2)
  norm_num at hmap
  rw [hG] at hs
  obtain ⟨hf,hg⟩ := hmap.lift ha hb (by norm_num : (0:ℝ) < 1/2) hs
  have e₁ : a.eval (-1) = 3/4 := by
    have h := ea Real.pi
    rw [hM] at h
    norm_num [gainRate, pump_eval, witnessQ_eval, witnessO_eval] at h
    exact h
  have e₂ : b.eval (1/3) = 13/36 := by
    obtain ⟨x,hx⟩ := (show (1/3 : ℝ) ∈ range Real.cos by rw [Real.range_cos]; norm_num)
    have h := eb x
    rw [hM] at h
    norm_num [lossRate, Real.cos_neg, hx, pump_eval, witnessQ_eval, witnessO_eval] at h
    exact h
  refine ⟨_,_,hf,hg,?_⟩
  norm_num [affineRate, shiftFromHalf_eval, e₁, e₂]

/-- The upper affine comparison also transfers a genuine empty case. -/
theorem filling_empty :
    (¬ ∃ u v, FillFeasible 1 (1/10) 8 (1/2) u v) ∧ fillValue 1 (1/10) 8 (1/2) = 0 := by
  have h : ¬ ∃ u v, FillFeasible 1 (1/10) 8 (1/2) u v := by
    rintro ⟨u,v,hf⟩
    obtain ⟨u',v',h',_⟩ := hf.move_to_half (by norm_num)
    norm_num at h'
    exact empty_circle.1 ⟨u',v',h'⟩
  exact ⟨h, (fillValue_zero_iff _ _ _ _).2 h⟩

end PriceOfLocality
