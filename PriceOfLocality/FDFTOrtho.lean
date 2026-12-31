import PriceOfLocality.FDFT

/-! Fourier orthogonality on a periodic ring, including the one-site case. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset Fin.NatCast

variable {N : ℕ}

theorem wave_pow (t : ℝ) (n : ℕ) : wave (t*n) = wave t ^ n := by
  rw [wave, wave, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

theorem angle_wave_period (i : Fin N) : wave (angle i * N) = 1 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  rw [angle, div_mul_cancel₀ _ hn, wave_pow]
  simp [wave, Complex.exp_two_pi_mul_I]

theorem angle_wave_ne {i j : Fin N} (h : i ≠ j) : wave (angle j - angle i) ≠ 1 := by
  have H (k : Fin N) : 0 ≤ angle k ∧ angle k < 2 * Real.pi := by
    have hn : (0:ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
    unfold angle
    exact ⟨by positivity, (div_lt_iff₀ hn).mpr
      (mul_lt_mul_of_pos_left (by exact_mod_cast k.isLt) Real.two_pi_pos)⟩
  intro e
  have hw : Real.cos (angle j - angle i) = 1 := by
    rw [← Complex.exp_ofReal_mul_I_re]
    exact congrArg Complex.re e
  have hd := (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [H i, H j] : -(2 * Real.pi) < angle j - angle i)
    (by linarith [H i, H j])).mp hw
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
  have hv := mul_left_cancel₀ Real.two_pi_pos.ne' ((div_left_inj' hn).mp (sub_eq_zero.mp hd))
  exact h (Fin.ext (by exact_mod_cast hv.symm))

theorem angle_char_sum {i j : Fin N} (h : i ≠ j) :
    ∑ x : Fin N, wave ((angle j - angle i) * x.val) = 0 := by
  have hp : wave (angle j - angle i) ^ N = 1 := by
    rw [← wave_pow, sub_mul, sub_eq_add_neg, wave_add, ← wave_star, angle_wave_period,
      angle_wave_period, star_one, mul_one]
  simp only [wave_pow]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => wave (angle j - angle i) ^ x),
    geom_sum_eq (angle_wave_ne h), hp, sub_self, zero_div]

theorem coeff_swap (i x : Fin N) : coeff i x = coeff x i := by
  unfold coeff angle
  congr 2
  ring

theorem coeff_shift [NeZero N] (i x : Fin N) (n : ℕ) :
    coeff i (x + (n : Fin N)) = coeff i x * wave (angle i * n) := by
  have hf (k : ℕ) : wave (angle i * ((k % N : ℕ) : ℝ)) = wave (angle i * k) := by
    have he : (N:ℝ) * ((k/N : ℕ) : ℝ) + ((k % N : ℕ) : ℝ) = k := by
      exact_mod_cast Nat.div_add_mod k N
    conv_rhs => rw [← he, mul_add, wave_add, ← mul_assoc, wave_pow, angle_wave_period, one_pow, one_mul]
  have hm : (x.val + (n:Fin N).val) % N = (x.val + n) % N := by
    rw [Fin.val_natCast, Nat.add_mod_mod]
  rw [coeff, coeff, Fin.val_add, hm, hf, Nat.cast_add, mul_add, wave_add, div_mul_eq_mul_div]

theorem coeff_ortho (i j : Fin N) :
    ∑ x : Fin N, star (coeff i x) * coeff j x = if i = j then (1:ℂ) else 0 := by
  split
  next hi =>
    subst j
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt i.isLt)
    simp only [coeff_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn]
  next hij =>
    have hs (x : Fin N) : star (coeff i x) * coeff j x =
        wave ((angle j - angle i) * x.val) / ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) := by
      rw [coeff, coeff, star_div₀, div_mul_div_comm, wave_star, ← wave_add, sub_mul,
        sub_eq_neg_add]
      simp
    simp only [hs, div_eq_mul_inv, ← sum_mul, angle_char_sum hij, zero_mul]

theorem forward (a : Fin N → Op N) (i : Fin N) :
    ∑ x, star (coeff i x) • site a x = a i := by
  simp only [site, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, coeff_ortho, ite_smul, one_smul, zero_smul]
  simp

end PriceOfLocality.RingCAR
