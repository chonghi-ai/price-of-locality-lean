import PriceOfLocality.U3CostGrid

/-! Fixed-parameter bounds for (6.14), from the discrete grid estimate. -/
noncomputable section
namespace PriceOfLocality.U3
open Real

theorem cost_length {N : ℕ} (hN : 1 ≤ N) {h D b : ℝ} (hh : 0 < h)
    (hD : 0 < D) (hb : 1 ≤ b) :
    let k := U2.tailLength N b D h
    (1/h)*(log b - log (2*N)) ≤ (k:ℝ)+1 ∧
      (k:ℝ) ≤ (1/h)*(log b + D) := by
  have hNb : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hN' : 1 ≤ 2*(N:ℝ) := by linarith
  have hp := zero_lt_one.trans_le hb
  have hn := zero_lt_one.trans_le hN'
  have hmax : max b (2*(N:ℝ)) / (2*N) ≤ b :=
    (div_le_iff₀ hn).mpr (max_le (le_mul_of_one_le_right hp.le hN')
      (le_mul_of_one_le_left hn.le hb))
  constructor
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ hh]
    apply le_trans _ ((U2.tailLength_le hh).mp le_rfl)
    rw [U2.threshold, log_div (hp.trans_le (le_max_left _ _)).ne' hn.ne']
    linarith only [log_le_log hp (le_max_left b (2*(N:ℝ))),hD]
  · refine (tail_length_strict hN hh hD b).le.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold U2.threshold
    exact add_le_add_left (log_le_log (div_pos (hp.trans_le (le_max_left _ _)) hn) hmax) _

/-- Uniform for all b ≥ 1, with the same N,D,h on both sides. -/
theorem cost_asymptotic {N : ℕ} (hN : 1 ≤ N) {h D : ℝ} (hh : 0 < h)
    (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b →
      let k := U2.tailLength N b D h
      let s := U2.coreZeros N k h
      |((2*(N+k):ℕ):ℝ) - (2/h)*log b| ≤ C ∧
        log (1 / gap (qPoly s b)) ≤ (1/h)*(log b)^2 + C*(1+log b) := by
  have hNb : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hl := log_nonneg (show 1 ≤ 2*(N:ℝ) by linarith)
  let C := 2*(N:ℝ) + (2/h)*(1+D+log (2*N))
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro b hb
  let k := U2.tailLength N b D h
  obtain ⟨hk₁, hk₂⟩ := cost_length hN hh hD hb
  have h₁ : (2/h)*(log b - log (2*N)) ≤ 2*((k:ℝ)+1) := by
    rw [show (2:ℝ)/h = 2*(1/h) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk₁ (by norm_num)
  have h₂ : 2*(k:ℝ) ≤ (2/h)*(log b + D) := by
    rw [show (2:ℝ)/h = 2*(1/h) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk₂ (by norm_num)
  have hq : 0 < (2:ℝ)/h := by positivity
  have hd := mul_nonneg hq.le hD.le
  have hn := mul_nonneg hq.le hl
  constructor
  · push_cast
    rw [abs_le]
    unfold C
    constructor
    · linarith only [h₁,hNb,hq,hd]
    · linarith only [h₂,hq,hn]
  · refine (cost_grid (k:=k) hN hh hb).trans ?_
    unfold C
    have hp := log_nonneg hb
    linarith only [h₂,hq,hn,mul_nonneg hn hp,mul_nonneg hd hp]

end PriceOfLocality.U3
