import PriceOfLocality.T6Odd
import PriceOfLocality.U1Limits

/-! The remaining theta formulas of Lemma 6.2 from the real Landen
transformation and the two lattice parity classes. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

theorem grid_modular {h : ℝ} (hh : 0 < h) :
    thetaRatio (exp (-(π^2)/h)) ^ 2 = (1 - U1.ripple h^2)/(1 + U1.ripple h^2) := by
  let q := exp (-(h/2))
  have hq : q ∈ Ioo (0:ℝ) 1 := ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩
  let d := descend (thetaMod q)
  have hd : d ∈ Ioo (0:ℝ) 1 := descend_mem (thetaMod_mem hq)
  have hm : mu d = h/2 := by
    have ht := thetaMod_log hq
    rw [show log q = -(h/2) from log_exp _] at ht
    rw [show d = descend (thetaMod q) from rfl,mu_double (thetaMod_mem hq)]
    linarith
  have he : -(π^2)/h = -2 * mu (compMod d) := by
    have hp := mu_dual hd
    rw [hm] at hp
    rw [div_eq_iff hh.ne']
    linarith
  rw [he,thetaNome_proved _ (compMod_mem hd),compMod_twice hd,grid_ratio thetaProduct_proved hh]
  unfold d descend thetaMod
  rw [compMod_twice (theta_square_mem (thetaRatio_mem hq))]

theorem delta_modular {h : ℝ} (hh : 0 < h) :
    let p := exp (-(π^2)/h)
    U1.delta h = 1/2 * (1 - theta4 p ^ 2 / theta3 p ^ 2) := by
  intro p
  have he := grid_modular hh
  rw [thetaRatio,div_pow] at he
  rw [he,U1.delta]
  field_simp
  ring

theorem ripple_modular {h : ℝ} (hh : 0 < h) :
    let p := exp (-(π^2)/h)
    U1.ripple h = theta2 (p^2) / theta3 (p^2) := by
  intro p
  have hp : p ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hh)⟩
  have hs := theta_square_mem hp
  apply (sq_eq_sq₀ (U1.ripple_pos hh).le
    (div_nonneg (theta2_nonneg hs.1.le) (theta_series hs).2.2.le)).mp
  rw [theta2_ratio hp,grid_modular hh]
  have hu : 0 < 1+U1.ripple h^2 := by positivity
  rw [eq_div_iff (by
    have hf := (U1.ripple_lt_one hh)
    have hf' := (U1.ripple_pos hh)
    exact ne_of_gt (add_pos zero_lt_one (div_pos (by nlinarith) hu)))]
  field_simp
  ring

theorem lemma_6_2_theta {h : ℝ} (hh : 0 < h) :
    let p := exp (-(π^2)/h)
    U1.ripple h = ∏' j : ℕ, tanh (((j:ℝ)+1/2)*h/2)^2 ∧
    U1.ripple h = theta4 (exp (-(h/2))) / theta3 (exp (-(h/2))) ∧
    U1.ripple h = theta2 (p^2) / theta3 (p^2) ∧
    U1.delta h = 1/2 * (1 - theta4 p ^ 2 / theta3 p ^ 2) :=
  ⟨by simp only [U1.ripple,U1.node_tanh],grid_ratio thetaProduct_proved hh,
    ripple_modular hh,delta_modular hh⟩

end PriceOfLocality.Ell
