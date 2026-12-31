import PriceOfLocality.F6Return
import PriceOfLocality.P6Translate

/-! The one-variable Fejér–Riesz factor with degree at most m and complex
coefficients. Continuity supplies the missing point of the parametrization. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real Set
variable {m : ℕ} {f g : ℝ → ℝ}

theorem ampl_eq_eval {P : ℂ[X]} (hp : P.natDegree ≤ m) (x : ℝ) :
    ampl (fun j : Fin (m+1) => P.coeff j.val) x = P.eval (wave x) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.sum_range]
  simp only [ampl,wave_pow]

theorem equal_from_cay (hf : Trig m f) (hg : Trig m g)
    (he : ∀ t, f (2*arctan t) = g (2*arctan t)) : ∀ x, f x = g x := by
  have h : EqOn f g (Ioo (-π) π) := by
    intro x hx
    have h1 := he (tan (x/2))
    rw [arctan_tan (by linarith [hx.1]) (by linarith [hx.2]),mul_div_cancel₀ _ two_ne_zero] at h1
    exact h1
  have hc := h.closure hf.continuous hg.continuous
  rw [closure_Ioo (by linarith [pi_pos] : -π ≠ π)] at hc
  intro x
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x (-π)
  rw [show -π+2*π = π by ring] at hj
  rw [← hf.periodic.sub_zsmul_eq j,← hg.periodic.sub_zsmul_eq j]
  exact hc (Ico_subset_Icc_self hj)

theorem fejer_riesz (hf : Trig m f) (hn : ∀ x, 0 ≤ f x) :
    ∃ u : Fin (m+1) → ℂ, ∀ x, linRate u x = f x := by
  obtain ⟨P,hp,he⟩ := circle_square hf hn
  refine ⟨fun j => P.coeff j.val, equal_from_cay (lin_trig _) hf ?_⟩
  intro t
  rw [linRate,ampl_eq_eval hp,he]

end PriceOfLocality.RingCAR
