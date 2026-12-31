import PriceOfLocality.S6Mu
import PriceOfLocality.EllSep

/-! Two elliptic expressions for the coefficient (2.7), and a sharp test case. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

theorem costCoeff_K {δ : ℝ} (hd : 0 < δ) (hu : δ < 1/2) :
    Lower.costCoeff mu δ = K (1-2*δ)/(π * K (2*√(δ*(1-δ)))) := by
  let s := δ/(1-δ)
  have hp : 0 < 1-δ := by linarith
  have hs : s ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hd hp, (div_lt_one hp).mpr (by linarith)⟩
  have he : descend (compMod s) = 1-2*δ := by
    rw [descend,compMod_twice hs]
    have h : 0 < 1+s := by have := hs.1; positivity
    rw [div_eq_iff h.ne']
    unfold s
    field_simp
    ring
  have hc : compMod (1-2*δ) = 2*√(δ*(1-δ)) := by
    rw [compMod,show 1-(1-2*δ)^2 = 2^2*(δ*(1-δ)) by ring,
      Real.sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have hmem := descend_mem (compMod_mem hs)
  have hm := mu_double (compMod_mem hs)
  rw [he] at hmem hm
  have e : mu s * mu (1-2*δ) = π^2/2 := by rw [hm]; nlinarith [mu_dual hs]
  change mu s / π^2 = _
  rw [←hc]
  have h1 := K_pos hmem
  have h2 := K_pos (compMod_mem hmem)
  rw [show mu (1-2*δ) = π * K (compMod (1-2*δ)) / (2*K (1-2*δ)) from rfl] at e
  field_simp at e ⊢
  nlinarith

theorem separation_sharp_example : mu (1/9) * mu (1/4) / π^2 = 1 := by
  have h : (1/4:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have h1 : descend (compMod (1/4)) = 3/5 := by
    rw [descend,compMod_twice h]
    norm_num
  have h2 : descend (3/5) = 1/9 := by
    rw [descend,compMod,show (1:ℝ)-(3/5)^2 = (4/5)^2 by norm_num, sqrt_sq (by norm_num)]
    norm_num
  rw [← h2,← h1,mu_double (descend_mem (compMod_mem h)),mu_double (compMod_mem h),
    div_eq_iff (by positivity : π^2 ≠ 0)]
  nlinarith [mu_dual h]

end PriceOfLocality.Ell
