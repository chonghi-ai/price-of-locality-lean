import PriceOfLocality.LBase

/-! The thermal cutoff (5.15)–(5.17). The loss at zero is controlled
directly for a normalized polynomial pair. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Real Set

def cutEps (δ κ : ℝ) : ℝ := (1+κ)*δ / (1 - (1+κ)*δ)
def cutL (δ κ : ℝ) : ℝ := log (1 / cutEps δ κ)
def cutS (δ κ : ℝ) : ℝ := (1/2) * log ((1-κ*δ)/(κ*δ))
def thermalY (q : ℝ[X]) : ℝ := log (2 / q.eval 0)
def cutCost (μ : ℝ → ℝ) (δ κ η : ℝ) : ℝ := μ (cutEps δ κ * exp η) / π^2
def thermalLog (x Y δ κ η ρ : ℝ) : ℝ :=
  max (x - log (cutS δ κ * (6.23 * Y + 10.35 * ρ) / (η * ρ))) 0

variable {δ κ β η ρ : ℝ} {m : ℕ} {q o : ℝ[X]}

theorem cutEps_mem (hd : 0 < δ) (hk : 0 ≤ κ) (hp : (1+κ)*δ < 1/2) :
    cutEps δ κ ∈ Ioo (0:ℝ) 1 := by
  have hd' : 0 < 1 - (1+κ)*δ := by linarith
  exact ⟨div_pos (by positivity) hd', (div_lt_one hd').mpr (by linarith)⟩

theorem cutL_pos (hd : 0 < δ) (hk : 0 ≤ κ) (hp : (1+κ)*δ < 1/2) :
    0 < cutL δ κ := by
  obtain ⟨h₁,h₂⟩ := cutEps_mem hd hk hp
  exact log_pos ((lt_div_iff₀ h₁).mpr (by simpa))

theorem cutS_pos (hd : 0 < δ) (hk : 0 < κ) (hp : (1+κ)*δ < 1/2) :
    0 < cutS δ κ := by
  have h := mul_pos hk hd
  exact mul_pos (by norm_num) (log_pos ((lt_div_iff₀ h).mpr (by linarith)))

theorem cutArgument_mem (hd : 0 < δ) (hk : 0 ≤ κ) (hp : (1+κ)*δ < 1/2)
    (he : η < cutL δ κ) : cutEps δ κ * exp η ∈ Ioo (0:ℝ) 1 := by
  have ha := (cutEps_mem hd hk hp).1
  unfold cutL at he
  rw [mul_comm]
  exact ⟨mul_pos (exp_pos η) ha,
    (lt_div_iff₀ ha).mp ((lt_log_iff_exp_lt (by positivity)).mp he)⟩

theorem cutCost_pos {μ : ℝ → ℝ} (hμ : muLog μ)
    (hd : 0 < δ) (hk : 0 ≤ κ) (hp : (1+κ)*δ < 1/2) (he : η < cutL δ κ) :
    0 < cutCost μ δ κ η := by
  obtain ⟨ha,hb⟩ := cutArgument_mem hd hk hp he
  have h := (log_pos ((lt_div_iff₀ ha).mpr (by simpa))).trans_le (hμ _ ha hb)
  exact div_pos h (pow_pos pi_pos _)

/-- The scalar Fermi tail at and beyond the cutoff. -/
theorem cutS_tail (hd : 0 < δ) (hk : 0 < κ) (hp : (1+κ)*δ < 1/2)
    (hβ : 0 < β) {t : ℝ} (ht : cutS δ κ / β ≤ t) :
    1/2 - target β t ≤ κ*δ := by
  have hl : 0 < κ*δ := mul_pos hk hd
  have hh : 0 < 1 - κ*δ := by linarith
  have h := (div_le_iff₀ hβ).mp ht
  unfold cutS at h
  have he : (1-κ*δ)/(κ*δ) ≤ exp (2*(β*t)) :=
    (log_le_iff_le_exp (div_pos hh hl)).mp (by linarith)
  rw [target, half_tanh_logistic, div_le_iff₀ (by positivity : 0 < 1+exp (2*(β*t)))]
  linarith only [(div_le_iff₀ hl).mp he]

theorem pump_height (hf : PolFeasible m δ β q o) :
    height (pump q o) = thermalY q := by
  rw [height, hf.pump_zero, thermalY, div_div_eq_mul_div, one_mul]

theorem thermalY_pos (hf : PolFeasible m δ β q o) (hn : bandMax q = 1) :
    0 < thermalY q := by
  apply log_pos
  rw [lt_div_iff₀ (hf.positive 0 zero_mem_band)]
  linarith [(hf.pump_unit hn zero_mem_band).2.2]

/-- The second inequality in (5.17). -/
theorem thermal_gap (hf : PolFeasible m δ β q o) (hn : bandMax q = 1) :
    thermalY q - log 2 ≤ log (1 / gap q) := by
  have hu := hf.positive 0 zero_mem_band
  have hg := hf.gap_mem.1
  have hm : gap q ≤ q.eval 0 := by
    rw [gap, hn, div_one]
    exact (bandMin_spec q).2 ⟨0,zero_mem_band,rfl⟩
  rw [thermalY, log_div (by norm_num) hu.ne', log_div one_ne_zero hg.ne', log_one]
  linarith only [log_le_log hg hm]

/-- The amplitude and the ratio in (5.11), without assuming either. -/
theorem thermal_ratio (hf : PolFeasible m δ β q o)
    (hd : 0 < δ) (hk : 0 < κ) (hp : (1+κ)*δ < 1/2) (hβ : 0 < β)
    {t : ℝ} (ht : t ∈ Icc (cutS δ κ / β) 1) :
    (pump q o).eval t ≤ (1+κ)*δ*q.eval t ∧
    (1-(1+κ)*δ)*q.eval t ≤ (pump q o).eval (-t) ∧
    0 < (pump q o).eval (-t) ∧
    (pump q o).eval t ≤ cutEps δ κ * (pump q o).eval (-t) := by
  have ht' : t ∈ band :=
    ⟨by linarith [div_pos (cutS_pos hd hk hp) hβ,ht.1],ht.2⟩
  have hq := hf.positive t ht'
  have h₁ : (pump q o).eval t ≤ (1+κ)*δ*q.eval t := by
    rw [← div_le_iff₀ hq]
    linarith only [(abs_le.mp (hf.pump_accuracy ht')).2,cutS_tail hd hk hp hβ ht.1]
  have h₂ : (1-(1+κ)*δ)*q.eval t ≤ (pump q o).eval (-t) := by
    linarith only [h₁, hf.pump_sum t]
  have hb : 0 < 1-(1+κ)*δ := by linarith
  refine ⟨h₁,h₂,(mul_pos hb hq).trans_le h₂, h₁.trans ?_⟩
  rw [cutEps, div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (1+κ)*δ)]

end PriceOfLocality.Lower
