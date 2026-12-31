import PriceOfLocality.C6Approx

/-! For a continuous symbol only, point samples have the same local limit as
cell averages.  This is used for exactly stationary finite rings. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real MeasureTheory Finset Filter Topology

variable {n : ℝ → ℝ} {N : ℕ}

theorem cell_gap (hn : symbol n) (i : Fin N) {ε : ℝ} (he : 0 < ε)
    (h : ∀ x ∈ Set.Icc (edge N i.val) (edge N (i.val+1)), |n x - n (angle i)| ≤ ε) :
    |cell n i - n (angle i)| ≤ ε := by
  have hp : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have e : (N:ℝ)/(2*π) * (∫ _x in edge N i.val..edge N (i.val+1), n (angle i)) =
      n (angle i) := by
    rw [intervalIntegral.integral_const,cell_length,smul_eq_mul]
    field_simp
  have hl (x : ℝ) (hx : x ∈ Set.uIoc (edge N i.val) (edge N (i.val+1))) :
      ‖n x - n (angle i)‖ ≤ ε := by
    rw [Set.uIoc_of_le (cell_le _ _)] at hx
    exact h x ⟨hx.1.le,hx.2⟩
  rw [cell,← e,← mul_sub,← intervalIntegral.integral_sub (symbol_integrable hn _ _)
    (continuous_const.intervalIntegrable _ _),abs_mul,abs_of_nonneg (by positivity),
    ← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const hl) (by positivity)).trans
  rw [cell_length,abs_of_nonneg (by positivity)]
  exact le_of_eq (by field_simp)

theorem cell_uniform (hn : symbol n) (hc : Continuous n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ i : Fin (l+1), |cell n i - n (angle i)| ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=-π) (b:=3*π)).uniformContinuousOn_of_continuous hc.continuousOn) ε he
  have u : Tendsto (fun l : ℕ => π/((l+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [u.eventually (gt_mem_nhds hδ)] with l hl
  intro i
  apply cell_gap hn i he
  intro x hx
  have ha : 0 ≤ angle i := by unfold angle; positivity
  have hb : angle i ≤ 2*π := by
    rw [angle,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt i.isLt)) (by positivity)
  have hu : |angle i-x| ≤ π := (cell_close i hx).trans
    (div_le_self pi_pos.le (by exact_mod_cast Nat.succ_pos l))
  obtain ⟨a,b⟩ := abs_le.mp hu
  have hd : dist (angle i) x < δ := by rw [Real.dist_eq];exact (cell_close i hx).trans_lt hl
  have hy := h (angle i) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ x
    ⟨by linarith,by linarith⟩ hd
  rw [dist_comm,Real.dist_eq] at hy
  exact hy.le

theorem mom_gap [NeZero N] (p q : Fin N → ℝ) (d : ℤ) {ε : ℝ}
    (h : ∀ i, |p i - q i| ≤ ε) : dist (fMom p d) (fMom q d) ≤ ε := by
  have ne : (N:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  rw [Complex.dist_eq,fMom,fMom,← mul_sub,← sum_sub_distrib,norm_mul,norm_inv,
    Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  have hu (i : Fin N) :
      ‖(p i:ℂ)*charW d (angle i) - (q i:ℂ)*charW d (angle i)‖ ≤ ε := by
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,char_norm,mul_one,Complex.norm_real]
    exact h i
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hu i)) (by positivity)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ ne]

def pointSamples (n : ℝ → ℝ) : ArrayN := fun _ i => n (angle i)

theorem point_samples (hn : symbol n) (hc : Continuous n) : samples (dataK n) (pointSamples n) := by
  have h (d : ℤ) : Tendsto (fun l => fMom (pointSamples n l) d) atTop (𝓝 (four n d)) := by
    apply (cell_converges hn d).congr_dist
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [cell_uniform hn hc (half_pos he)] with l hl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact (mom_gap _ _ _ hl).trans_lt (half_lt_self he)
  exact (tendsto_pi_nhds.mpr h).prodMk_nhds (tendsto_pi_nhds.mpr one_converges)

end PriceOfLocality.Chain
