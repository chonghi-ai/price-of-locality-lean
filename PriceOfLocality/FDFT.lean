import PriceOfLocality.FBase

/-! The position annihilators are inverse Fourier transforms of the momentum modes. -/
noncomputable section
namespace PriceOfLocality.RingCAR

def wave (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

variable {N : ℕ}

def coeff (i x : Fin N) : ℂ := wave (angle i * x.val) / (Real.sqrt N : ℂ)

def site (a : Fin N → Op N) (x : Fin N) : Op N := ∑ i, coeff i x • a i

theorem wave_star (t : ℝ) : star (wave t) = wave (-t) := by
  simp [wave, ← Complex.exp_conj]

theorem wave_add (t u : ℝ) : wave (t + u) = wave t * wave u := by
  simp [wave, add_mul, Complex.exp_add]

theorem wave_norm (t : ℝ) : star (wave t) * wave t = 1 := by
  rw [wave_star, ← wave_add, neg_add_cancel]
  simp [wave]

theorem wave_sum (t : ℝ) : wave t + star (wave t) = ((2 * Real.cos t : ℝ) : ℂ) := by
  rw [wave_star]
  simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

theorem coeff_norm (i x : Fin N) : star (coeff i x) * coeff i x = (N : ℂ)⁻¹ := by
  have hn : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  rw [coeff, star_div₀, div_mul_div_comm, wave_norm, one_div]
  simp [hn]

end PriceOfLocality.RingCAR
