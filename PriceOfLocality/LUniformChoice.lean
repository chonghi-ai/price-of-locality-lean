import PriceOfLocality.LThermReduce

/-! Choice of fixed cutoff parameters in Corollary 5.6.
The approach to (κ, η) = (0,0) can be diagonal. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Set Filter Topology

def costCoeff (μ : ℝ → ℝ) (δ : ℝ) : ℝ := μ (δ / (1-δ)) / π^2

variable {μ : ℝ → ℝ} {δ ε : ℝ}

theorem costCoeff_pos (hμ : muLog μ) (hd : 0 < δ) (hu : δ < 1/2) :
    0 < costCoeff μ δ := by
  have hden : 0 < 1-δ := by linarith
  have hl := div_pos hd hden
  have hh : δ / (1-δ) < 1 := (div_lt_one hden).mpr (by linarith)
  have hp := (log_pos ((lt_div_iff₀ hl).mpr (by simpa))).trans_le (hμ _ hl hh)
  exact div_pos hp (pow_pos pi_pos _)

theorem cutEps_continuous (hu : δ < 1/2) :
    ContinuousAt (cutEps δ) 0 := by
  have h : ContinuousAt (fun t : ℝ => (1+t)*δ) 0 :=
    (continuousAt_const.add continuousAt_id).mul continuousAt_const
  exact h.div (continuousAt_const.sub h) (by dsimp; linarith)

theorem cutCost_continuous (hcont : ContinuousOn μ (Ioo 0 1))
    (hd : 0 < δ) (hu : δ < 1/2) :
    ContinuousAt (fun t : ℝ => cutCost μ δ t t) 0 := by
  have h : ContinuousAt (fun t => cutEps δ t * exp t) 0 :=
    (cutEps_continuous hu).mul continuous_exp.continuousAt
  have h0 : cutEps δ 0 * exp 0 ∈ Ioo (0:ℝ) 1 := by
    rw [exp_zero,mul_one]
    exact cutEps_mem hd le_rfl (by simpa using hu)
  exact ((hcont.continuousAt (isOpen_Ioo.mem_nhds h0)).comp (f := fun t => cutEps δ t * exp t) h).div_const _

/-- The same pair κ, η is used for every m, β and every feasible pair. -/
theorem uniform_choice (hcont : ContinuousOn μ (Ioo 0 1))
    (hd : 0 < δ) (hu : δ < 1/2) (he : 0 < ε) :
    ∃ κ η : ℝ, 0 < κ ∧ κ ≤ 1 ∧ (1+κ)*δ < 1/2 ∧
      0 < η ∧ η < cutL δ κ ∧ η < 5 ∧ costCoeff μ δ - ε/2 < cutCost μ δ κ η := by
  have h0 : (1+(0:ℝ))*δ < 1/2 := by simpa using hu
  have ha : ∀ᶠ t : ℝ in 𝓝 0, (1+t)*δ < 1/2 :=
    ((continuousAt_const.add continuousAt_id).mul continuousAt_const).eventually_lt
      continuousAt_const h0
  have hc : ContinuousAt (cutL δ) 0 :=
    (continuousAt_const.div (cutEps_continuous hu)
      (cutEps_mem hd le_rfl h0).1.ne').log (div_pos one_pos (cutEps_mem hd le_rfl h0).1).ne'
  have hl : ∀ᶠ t : ℝ in 𝓝 0, t < cutL δ t :=
    continuousAt_id.eventually_lt hc (cutL_pos hd le_rfl h0)
  have hgood : ∀ᶠ t : ℝ in 𝓝 0, costCoeff μ δ - ε/2 < cutCost μ δ t t := by
    apply (cutCost_continuous hcont hd hu).tendsto.eventually_const_lt
    simp only [cutCost,cutEps,costCoeff,add_zero,one_mul,exp_zero,mul_one]
    linarith
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := eventually_lt_nhds zero_lt_one
  have hr : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t,ht,ht1,hp,htL,htC⟩ :=
    (hr.and ((h1.and (ha.and (hl.and hgood))).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,t,ht,ht1.le,hp,ht,htL,by linarith,htC⟩

end PriceOfLocality.Lower
