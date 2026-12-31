import PriceOfLocality.EllLog
import PriceOfLocality.EllTheta
import PriceOfLocality.LUniformChoice

/-! Recover the middle equality of (6.3) at the chosen error.
Only the classical product and nome relations enter as extra hypotheses. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

theorem critical_at (hp : thetaProduct) (hn : thetaNome) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) :
    let s := δ/(1-δ)
    let h := 4 * mu (compMod s)
    0 < h ∧ U1.delta h = δ ∧ 1/h = Lower.costCoeff mu δ := by
  let s := δ/(1-δ)
  have h1 : 0 < 1-δ := by linarith
  have hs : s ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hd h1, (div_lt_one h1).mpr (by linarith)⟩
  have hm := compMod_mem hs
  have hm' := mu_pos hm
  have hh := mul_pos (by norm_num : (0:ℝ) < 4) hm'
  have hw : U1.ripple (4 * mu (compMod s)) ^ 2 = s := by
    rw [grid_ratio hp hh, show -(4 * mu (compMod s)/2) = -2 * mu (compMod s) by ring,
      hn _ hm, compMod_twice hs]
  refine ⟨hh, ?_, ?_⟩
  · change U1.ripple (4 * mu (compMod s)) ^ 2 / (1 + U1.ripple (4 * mu (compMod s)) ^ 2) = δ
    rw [hw, div_eq_iff (by linarith [hs.1] : 1+s ≠ 0)]
    dsimp only [s]
    field_simp
    ring
  · change 1 / (4 * mu (compMod s)) = mu s / π^2
    rw [div_eq_div_iff hh.ne' (pow_pos pi_pos 2).ne']
    linarith [mu_dual hs]

theorem critical (hp : thetaProduct) (hn : thetaNome) {δ : ℝ}
    (hd : 0 < δ) (hu : δ < 1/2) :
    ∃ h : ℝ, 0 < h ∧ U1.delta h = δ ∧ 1/h = Lower.costCoeff mu δ :=
  ⟨_,critical_at hp hn hd hu⟩

/-- At the self-complementary modulus the spacing is 2π and the original
nome is exp(-π). No classical theta identity is used in this check. -/
theorem self_complementary :
    let s := 1 / √(2:ℝ)
    s ∈ Ioo (0:ℝ) 1 ∧ compMod s = s ∧ mu s = π/2 ∧
      4 * mu (compMod s) = 2*π ∧ exp (-2 * mu s) = exp (-π) := by
  let s := 1 / √(2:ℝ)
  have h2 : 1 < √(2:ℝ) := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hs : s ∈ Ioo (0:ℝ) 1 :=
    ⟨by unfold s; positivity, (div_lt_one (by positivity : 0 < √(2:ℝ))).mpr h2⟩
  have he : compMod s = s := by
    have he2 : s^2 = 1 / 2 := by
      dsimp [s]
      rw [div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),one_pow]
    exact (sq_eq_sq₀ (compMod_mem hs).1.le hs.1.le).mp
      (by rw [compMod_sq hs,he2]; norm_num)
  have hm : mu s = π/2 := by
    unfold mu
    rw [he]
    have hp := K_pos hs
    field_simp
  refine ⟨hs,he,hm,?_,?_⟩
  · change 4 * mu (compMod s) = 2*π
    rw [he,hm]; ring
  · change exp (-2 * mu s) = exp (-π)
    rw [hm]; ring_nf

end PriceOfLocality.Ell
