import PriceOfLocality.LSquare
import PriceOfLocality.LReplace

/-! Passing from the far-factor bound to the sharp zero count (5.12). -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Set Real

theorem farPoly_as_norm {B : ℝ[X]} (h0 : 0 < B.eval 0) {R t : ℝ} (ht : |t| < R) :
    (farPoly B R).eval t = B.eval 0 * ‖factors (far (rootsC B) R) t‖ := by
  have hp := farPoly_positive h0 ht
  have he := congrArg norm (farPoly_eval B R (t : ℂ))
  rw [rootsC_eval_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] at he
  exact he

theorem farPoly_lower {B : ℝ[X]} (h0 : 0 < B.eval 0) {R t η : ℝ} (ht : |t| < R)
    (hf : |log (‖factors (far (rootsC B) R) t‖ /
      ‖factors (far (rootsC B) R) (-(t:ℂ))‖)| ≤ η) :
    (farPoly B R).eval (-t) ≤ exp η * (farPoly B R).eval t := by
  have ht' : |-t| < R := by rwa [abs_neg]
  have hp := farPoly_positive h0 ht
  have hq := farPoly_positive h0 ht'
  have hl : -η ≤ log ((farPoly B R).eval t / (farPoly B R).eval (-t)) := by
    rw [farPoly_as_norm h0 ht, farPoly_as_norm h0 ht',
      mul_div_mul_left _ _ h0.ne', Complex.ofReal_neg]
    exact (abs_le.mp hf).1
  rw [le_log_iff_exp_le (div_pos hp hq), exp_neg, ← one_div,
    div_le_div_iff₀ (exp_pos η) hq, one_mul, mul_comm] at hl
  exact hl

theorem half_ratio {B : ℝ[X]} {H : Multiset ℂ} {R t η ε : ℝ}
    (h0 : 0 < B.eval 0) (he : 0 < ε) (ht : |t| < R)
    (hrat : 0 < B.eval (-t) ∧ B.eval t ≤ ε * B.eval (-t))
    (hsq : ∀ x : ℝ, (nearPoly B R).eval x = ‖factors H x‖ ^ 2)
    (hf : |log (‖factors (far (rootsC B) R) t‖ /
      ‖factors (far (rootsC B) R) (-(t:ℂ))‖)| ≤ η) :
    factors H (-(t:ℂ)) ≠ 0 ∧
    (‖factors H t‖ / ‖factors H (-(t:ℂ))‖)^2 ≤ ε * exp η := by
  have hfac (x : ℝ) : B.eval x = ‖factors H x‖^2 * (farPoly B R).eval x := by
    have hd := congrArg (eval x) (root_decomposition h0 R)
    rw [eval_mul, hsq] at hd
    exact hd
  have hfn : factors H (-(t:ℂ)) ≠ 0 := by
    intro hn
    have h := hrat.1
    rw [hfac, Complex.ofReal_neg, hn, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    exact (lt_irrefl _ h)
  refine ⟨hfn, ?_⟩
  rw [div_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hfn) _)]
  apply le_of_mul_le_mul_right _ (farPoly_positive h0 ht)
  calc
    _ = B.eval t := (hfac t).symm
    _ ≤ ε * B.eval (-t) := hrat.2
    _ = ε * (‖factors H (-(t:ℂ))‖^2 * (farPoly B R).eval (-t)) := by
      rw [hfac, Complex.ofReal_neg]
    _ ≤ ε * (‖factors H (-(t:ℂ))‖^2 * (exp η * (farPoly B R).eval t)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (farPoly_lower h0 ht hf) (sq_nonneg _)) he.le
    _ = _ := by ring

theorem positive_count_core {μ : ℝ → ℝ} {B : ℝ[X]} {m : ℕ} {ε a ρ η : ℝ}
    (hμ : muLog μ) (hsep : separation μ) (hm : 1 ≤ m) (_hdeg : B.natDegree ≤ m)
    (hB : ∀ t ∈ band, 0 ≤ B.eval t ∧ B.eval t ≤ 1) (h0 : 0 < B.eval 0)
    (ha : 0 < a) (_ha1 : a < 1) (he : 0 < ε) (_he1 : ε < 1)
    (hrat : ∀ t ∈ Icc a 1, 0 < B.eval (-t) ∧ B.eval t ≤ ε * B.eval (-t))
    (hr : 0 < ρ) (hrm : ρ ≤ (m:ℝ)) (hη : 0 < η) (hηL : η < log (1 / ε))
    (R : ℝ) (hR : 0 < R) (hRm : R ≤ ρ / (m:ℝ))
    (hf : ∀ t : ℝ, |t| ≤ alpha (height B) ρ η * R →
       |log (‖factors (far (rootsC B) R) t‖ / ‖factors (far (rootsC B) R) (-(t:ℂ))‖)| ≤ η) :
    2 * (μ (ε * exp η) / π^2) * max (log (alpha (height B) ρ η * R / a)) 0 ≤
      (count (rootsC B) R : ℝ) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hR1 := hRm.trans ((div_le_one hm').mpr hrm)
  let τ := alpha (height B) ρ η * R
  have hY : 0 ≤ height B := log_nonneg ((one_le_div h0).mpr (hB 0 zero_mem_band).2)
  have ha0 : 0 < alpha (height B) ρ η := by
    unfold alpha
    exact lt_min (by norm_num) (by positivity)
  have hτ0 := mul_pos ha0 hR
  have hτ : τ < R := by
    apply mul_lt_of_lt_one_left hR
    exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  rcases le_or_gt τ a with h | h
  · rw [max_eq_right (log_nonpos (div_pos hτ0 ha).le ((div_le_one ha).mpr h)), mul_zero]
    exact Nat.cast_nonneg _
  have hv : ε * exp η < 1 := by
    rw [mul_comm, ← lt_div_iff₀ he, ← lt_log_iff_exp_lt (by positivity)]
    exact hηL
  obtain ⟨H, _, hn, hcard, _, _, hsq⟩ :=
    near_square h0 (fun x hx => (hB x hx).1) hR1
  have hbound := count_separation hμ hsep hn ha h (mul_pos he (exp_pos η)) hv (by
    intro t ht
    have htτ : |t| ≤ τ := by rw [abs_of_pos (ha.trans_le ht.1)]; exact ht.2
    exact half_ratio h0 he (htτ.trans_lt hτ)
      (hrat t ⟨ht.1, ht.2.trans (hτ.le.trans hR1)⟩) (fun x => (hsq x).1) (hf t htτ))
  rw [max_eq_left (log_pos ((one_lt_div ha).mpr h)).le, hcard, Nat.cast_mul,
    Nat.cast_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

end PriceOfLocality.Lower
