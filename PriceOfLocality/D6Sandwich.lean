import PriceOfLocality.D6SOS
import PriceOfLocality.D6Right

/-! Finite-parameter Corollary 7.4. The LP witness gives both rates at the
same temperature, with an explicit number of amplitudes per sign. -/
noncomputable section
namespace PriceOfLocality.Dim
open Real Polynomial
variable {D m : ℕ} {δ β μ r : ℝ} {q o : ℝ[X]}

theorem occupation_scaled (hD : 1 ≤ D) (β μ : ℝ) (x : Pt D) :
    occupation β μ x = 1/2 - target (β * (D + |μ|/2)) (scaled μ x) := by
  obtain ⟨s,hs⟩ := (show scaled μ x ∈ Set.range cos by rw [range_cos]; exact scaled_mem hD μ x)
  have hw := width_pos hD μ
  have he : 2*(β * (D + |μ|/2)) * scaled μ x = β * energy μ x := by
    rw [scaled,show 2*(β * (D + |μ|/2)) = β*width D μ by unfold width; ring]
    field_simp
  rw [← hs,← thermal_eq,thermal,hs,he,occupation]

theorem lift_rates (hD : 1 ≤ D)
    (h : LPFeasible m δ (β * (D + |μ|/2)) q o r) (hr : 0 < r) :
    let u := fun x : Pt D => (pump q o).eval (scaled μ x)
    let v := fun x : Pt D => (pump q o).eval (-scaled μ x)
    Rate m (1+(D+1)^2) u ∧ Rate m (1+(D+1)^2) v ∧
      Feasible m δ β μ u v ∧ r ≤ ratio u v := by
  have hp := h.toPol hr
  have hb : ∀ t ∈ band, 0 ≤ (pump q o).eval t := fun _ ht => (h.pump_bounds ht).1
  have hu := poly_rate h.pump_degree hb hD μ (s:=1) (by norm_num)
  have hv := poly_rate h.pump_degree hb hD μ (s:=-1) (by norm_num)
  simp only [one_mul] at hu
  simp only [neg_one_mul] at hv
  intro u v
  have he (x : Pt D) : u x + v x = q.eval (scaled μ x) := h.pump_sum _
  have hf : Feasible m δ β μ u v := by
    refine ⟨⟨_,hu⟩,⟨_,hv⟩,fun x => ?_,fun x => ?_⟩
    · rw [he]
      exact hp.positive _ (scaled_mem hD _ _)
    · rw [he,occupation_scaled hD]
      exact hp.pump_accuracy (scaled_mem hD _ _)
  refine ⟨hu,hv,hf,hf.ratio_floor hr.le (fun x => ?_)⟩
  rw [he]
  exact ⟨h.lower _ (scaled_mem hD _ _),h.upper _ (scaled_mem hD _ _)⟩

theorem sandwich_left (hD : 1 ≤ D) (m : ℕ) (δ β μ : ℝ) :
    circValue m δ (β * (D + |μ|/2)) ≤ value D m δ β μ := by
  rw [circValue_eq_polValue,polValue_eq_lpValue]
  rcases lt_or_ge 0 (lpValue m δ (β * (D + |μ|/2))) with hr|hr
  · obtain ⟨q,o,h⟩ := lpValue_attained m δ (β * (D + |μ|/2))
    obtain ⟨_,_,hf,hl⟩ := lift_rates hD h hr
    exact hl.trans ((value_lub _ _ _ _ _).1 (Set.mem_insert_of_mem _ ⟨_,_,hf,rfl⟩))
  · exact hr.trans (value_mem _ _ _ _ _).1

theorem dimension_sandwich (hD : 1 ≤ D) (hμ : |μ| < 2*D) (m : ℕ) (δ β : ℝ) :
    circValue m δ (β * (D + |μ|/2)) ≤ value D m δ β μ ∧
    value D m δ β μ ≤ circValue m δ (β * min 1 (D - |μ|/2)) :=
  ⟨sandwich_left hD _ _ _ _,sandwich_right hD _ _ _ hμ⟩

end PriceOfLocality.Dim
