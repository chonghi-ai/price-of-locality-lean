import PriceOfLocality.T6Nome
import PriceOfLocality.EllGrid

/-! A simultaneous product/nome check at the self-complementary modulus,
plus a distinct modulus to distinguish the two directions. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

theorem theta_self :
    let q := exp (-π)
    q ∈ Ioo (0:ℝ) 1 ∧
    HasProd (fun j : ℕ => ((1-q^(2*j+1))/(1+q^(2*j+1)))^2) (thetaRatio q) ∧
    (thetaRatio q)^2 = 1/√(2:ℝ) ∧ U1.ripple (2*π)^2 = 1/√(2:ℝ) := by
  have hq : exp (-π) ∈ Ioo (0:ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos pi_pos)⟩
  obtain ⟨hs,hc,_,_,he⟩ := self_complementary
  have ht := thetaNome_proved _ hs
  rw [he,hc] at ht
  refine ⟨hq,thetaProduct_proved _ hq,ht,?_⟩
  rw [grid_ratio thetaProduct_proved (by positivity),show 2*π/2 = π by ring,ht]

theorem theta_half :
    let q := exp (-2*mu (1/2))
    q ∈ Ioo (0:ℝ) 1 ∧ (thetaRatio q)^2 = compMod (1/2) ∧
    (thetaRatio q)^2 ≠ 1/2 := by
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have ht := thetaNome_proved _ hs
  refine ⟨⟨exp_pos _,exp_lt_one_iff.mpr (by linarith [mu_pos hs])⟩,ht,?_⟩
  rw [ht]
  intro he
  have h := compMod_sq hs
  rw [he] at h
  norm_num at h

end PriceOfLocality.Ell
