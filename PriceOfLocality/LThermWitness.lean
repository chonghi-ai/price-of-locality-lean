import PriceOfLocality.LThermReduce

/-! A nonzero positive part in (5.17) at an actual normalized feasible pair.
The rational parameters here are for the audit only. No decimal approximation
of a transcendental function is used. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Real Set

def cutWitnessQ : ℝ[X] :=
  C (1/1000000000001 : ℝ) * (1 + C 1000000000000 * X^2)
def cutWitnessO : ℝ[X] := C (1000000/1000000000001 : ℝ) * X

theorem cutWitnessQ_eval (t : ℝ) :
    cutWitnessQ.eval t = (1 + 1000000000000*t^2) / 1000000000001 := by
  simp [cutWitnessQ]
  ring

theorem cutWitnessO_eval (t : ℝ) :
    cutWitnessO.eval t = 1000000*t/1000000000001 := by
  simp [cutWitnessO]
  ring

theorem cutWitness_max : bandMax cutWitnessQ = 1 := by
  apply (bandMax_spec cutWitnessQ).unique
  refine ⟨⟨1,by norm_num [band],by norm_num [cutWitnessQ_eval]⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  change cutWitnessQ.eval t ≤ 1
  rw [cutWitnessQ_eval]
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]

theorem cutWitness_error {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    |1000000*t/(1+1000000000000*t^2) - (1/2:ℝ)*tanh (1000000000000*t)| ≤
      1999999/4000000 := by
  let r := 1000000*t/(1+1000000000000*t^2)
  let z := 2*(1000000000000*t)
  have hq : 0 < 1+1000000000000*t^2 := by positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith only [sq_nonneg (1000000*t-1)])
  have hz : 0 ≤ z := by unfold z; positivity
  have he : 0 < 1 + exp z := by positivity
  have he' := add_one_le_exp z
  have hg : 1/(1+exp z) ≤ 1/2 := (div_le_iff₀ he).mpr (by linarith)
  have hg' : 0 ≤ 1/(1+exp z) := by positivity
  have hid : 1/2 - 1/2*tanh (1000000000000*t) = 1/(1+exp z) :=
    half_tanh_logistic _
  change |r - (1/2:ℝ)*tanh (1000000000000*t)| ≤ _
  apply abs_le.mpr
  constructor
  · rcases le_or_gt z 1 with h | h
    · have h1 := (abs_le.mp (abs_exp_sub_one_le (x := (1:ℝ)) (by norm_num))).2
      rw [abs_one] at h1
      have h2 : 1/4 ≤ 1/(1+exp z) := by
        rw [le_div_iff₀ he]
        linarith only [exp_monotone h,h1]
      linarith only [hid,h2,hr]
    · have h2 : 1/4000000 ≤ r := by
        rw [show r = 1000000*t/(1+1000000000000*t^2) from rfl, le_div_iff₀ hq]
        unfold z at h
        linarith only [h,mul_nonneg ht (sub_nonneg.mpr hu)]
      linarith only [hid,h2,hg']
  · rcases le_or_gt z 2 with h | h
    · have h2 : r ≤ 1/4 := by
        rw [show r = 1000000*t/(1+1000000000000*t^2) from rfl, div_le_iff₀ hq]
        unfold z at h
        linarith only [h,sq_nonneg t]
      linarith only [hid,hg,h2]
    · have h2 : 1/(1+exp z) ≤ 1/4 := (div_le_iff₀ he).mpr (by linarith)
      linarith only [hid,h2,hr']

theorem cutWitness_feasible :
    PolFeasible 2 (1999999/4000000) 1000000000000 cutWitnessQ cutWitnessO := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · unfold cutWitnessQ
    exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
  · unfold cutWitnessO
    exact (natDegree_C_mul_le _ _).trans (by simp)
  · intro t
    rw [cutWitnessQ_eval,cutWitnessQ_eval,neg_sq]
  · intro t
    rw [cutWitnessO_eval,cutWitnessO_eval,mul_neg,neg_div]
  · intro t _
    rw [cutWitnessO_eval,cutWitnessQ_eval]
    exact abs_le.mpr ⟨by linarith only [sq_nonneg (1000000*t+1)],
      by linarith only [sq_nonneg (1000000*t-1)]⟩
  · intro t _
    rw [cutWitnessQ_eval]
    positivity
  · intro t ht
    rw [cutWitnessO_eval,cutWitnessQ_eval,div_div_div_cancel_right₀ (by norm_num :
      (1000000000001:ℝ) ≠ 0), target]
    rcases le_total 0 t with h | h
    · exact cutWitness_error h ht.2
    · have h' := cutWitness_error (neg_nonneg.mpr h) (show -t ≤ 1 by linarith [show -1 ≤ t from ht.1])
      rw [mul_neg,neg_div,neg_sq,mul_neg,tanh_neg,mul_neg,neg_sub_neg,abs_sub_comm] at h'
      exact h'

/-- Under the same data, the nontrivial separation interval (a, αR) at
R = ρ/m = 1 is nonempty, and the positive part in (5.17) is strictly positive. -/
theorem thermal_active :
    let δ : ℝ := 1999999/4000000
    let κ : ℝ := 1/8000000
    let β : ℝ := 1000000000000
    let η := κ
    let Y := thermalY cutWitnessQ
    PolFeasible 2 δ β cutWitnessQ cutWitnessO ∧ bandMax cutWitnessQ = 1 ∧
    0 < δ ∧ δ < 1/2 ∧ 0 < κ ∧ κ ≤ 1 ∧ (1+κ)*δ < 1/2 ∧
    0 < η ∧ η < cutL δ κ ∧ η < 5 ∧ 0 < β ∧
    0 < cutS δ κ / β ∧ cutS δ κ / β < alpha Y 2 η ∧
    0 < thermalLog (log (β/2)) Y δ κ η 2 := by
  intro δ κ β η Y
  have hd : 0 < δ := by norm_num [δ]
  have hk : 0 < κ := by norm_num [κ]
  have hp : (1+κ)*δ < 1/2 := by norm_num [κ,δ]
  have he : 0 < η := hk
  have h5 : η < 5 := by norm_num [η,κ]
  have hb : 0 < β := by norm_num [β]
  have hl : η < cutL δ κ := by
    have eh := (abs_le.mp (abs_exp_sub_one_le (x := η) (by norm_num [η,κ]))).2
    rw [abs_of_pos he] at eh
    apply (lt_log_iff_exp_lt (by norm_num [cutEps,δ,κ] : 0 < 1/cutEps δ κ)).mpr
    exact lt_of_le_of_lt (show exp η ≤ 1 + 2*η by linarith)
      (by norm_num [cutEps,η,δ,κ])
  have e50 : (2:ℝ)^50 ≤ exp 50 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) 50
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hs := cutS_pos hd hk hp
  have hs' : cutS δ κ ≤ 25 := by
    have h : log ((1-κ*δ)/(κ*δ)) ≤ 50 := by
      rw [log_le_iff_le_exp (by norm_num [δ,κ])]
      exact le_trans (by norm_num [δ,κ]) e50
    unfold cutS
    linarith only [h]
  have hy : 0 < Y := thermalY_pos cutWitness_feasible cutWitness_max
  have hy' : Y ≤ 50 := by
    rw [show Y = log (2 / cutWitnessQ.eval 0) from rfl, cutWitnessQ_eval,
      log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num) e50
  refine ⟨cutWitness_feasible,cutWitness_max,hd,by norm_num [δ],hk,by norm_num [κ],
    hp,he,hl,h5,hb,div_pos hs hb,?_,?_⟩
  · rw [cut_alpha hy.le (by norm_num) h5,
      div_lt_div_iff₀ hb (by positivity)]
    have h := mul_le_mul_of_nonneg_right hs'
      (by positivity : 0 ≤ 6.23 * Y + 10.35 * 2)
    change cutS δ κ * (6.23 * Y + 10.35 * 2) < (1/8000000 : ℝ)*1000000000000
    linarith only [h,hy']
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [sub_pos,log_lt_log_iff (by positivity) (by positivity),div_lt_div_iff₀ (by positivity)
      (by norm_num)]
    have h := mul_le_mul_of_nonneg_right hs'
      (by positivity : 0 ≤ 6.23 * Y + 10.35 * 2)
    unfold β η κ
    unfold κ at h
    linarith only [h,hy']

end PriceOfLocality.Lower
