import PriceOfLocality.C6Approx

/-! Exact interpolation of a fixed set of Fourier coefficients on large rings. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Real Topology

def band (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)

def correction (n : ℝ → ℝ) (m : ℕ) {N : ℕ} (i : Fin N) : ℂ :=
  ∑ b ∈ band m, (four n b - fMom (N:=N) (cell n) b) * charW (-b) (angle i)

def adjusted (n : ℝ → ℝ) (m : ℕ) {N : ℕ} (i : Fin N) : ℝ :=
  cell n i + (correction n m i).re

variable {N m : ℕ} {n : ℝ → ℝ}

theorem band_mem (d : ℤ) : d ∈ band m ↔ d.natAbs ≤ m := by
  rw [band,mem_Icc]
  omega

theorem mom_star (p : Fin N → ℝ) (d : ℤ) : star (fMom p d) = fMom p (-d) := by
  rw [fMom,star_mul,star_inv₀,star_natCast,star_sum,mul_comm]
  simp only [fMom,star_mul,charW_star,Complex.star_def,Complex.conj_ofReal,mul_comm]

theorem four_star (hn : symbol n) (d : ℤ) : star (four n d) = four n (-d) := by
  apply tendsto_nhds_unique (cell_converges hn d).star
  simpa only [mom_star] using cell_converges hn (-d)

theorem correction_real (hn : symbol n) (m : ℕ) (i : Fin N) :
    ((correction n m i).re : ℂ) = correction n m i := by
  rw [← Complex.conj_eq_iff_re,starRingEnd_apply,correction,star_sum]
  apply sum_bij (fun b _ => -b)
  · simp [band_mem]
  · exact fun _ _ _ _ h => neg_injective h
  · intro b hb
    exact ⟨-b,by simpa only [band_mem,Int.natAbs_neg] using hb, neg_neg _⟩
  · intro b _
    rw [star_mul,star_sub,four_star hn,mom_star,charW_star,mul_comm]

theorem character_mean [NeZero N] {d b : ℤ} (h : (d-b).natAbs < N) :
    (N:ℂ)⁻¹ * ∑ i : Fin N, charW (-b) (angle i) * charW d (angle i) =
      if b = d then 1 else 0 := by
  simpa only [fMom,Complex.ofReal_one,one_mul,sub_eq_zero,eq_comm (a:=d),
    ← charW_add,show -b+d = d-b by ring] using mom_one_small h

theorem match_mom [NeZero N] (hn : symbol n) (hl : 2*m < N) {d : ℤ} (hd : d.natAbs ≤ m) :
    fMom (N:=N) (adjusted n m) d = four n d := by
  have aux (b : ℤ) (hb : b ∈ band m) :
      (N:ℂ)⁻¹ * ∑ i : Fin N, (four n b - fMom (N:=N) (cell n) b) * charW (-b) (angle i) *
        charW d (angle i) =
      if b = d then four n b - fMom (N:=N) (cell n) b else 0 := by
    have hs := (band_mem _).mp hb
    simp only [mul_assoc,← mul_sum]
    rw [mul_left_comm,character_mean (by omega)]
    split <;> simp
  rw [fMom]
  simp only [adjusted,Complex.ofReal_add,correction_real hn]
  simp only [correction,add_mul,sum_mul,
    sum_add_distrib,mul_add]
  rw [show (N:ℂ)⁻¹ * ∑ i : Fin N, (cell n i:ℂ) * charW d (angle i) =
    fMom (N:=N) (cell n) d from rfl,sum_comm,mul_sum]
  rw [sum_congr rfl aux]
  simp [(band_mem _).mpr hd]

theorem corr_bound [NeZero N] (hn : symbol n) (m : ℕ) (i : Fin N) :
    |(correction n m i).re| ≤ (∑ d ∈ band m, π * |(d:ℝ)|)/N := by
  apply (Complex.abs_re_le_norm _).trans
  rw [correction,sum_div]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d _
  rw [norm_mul,char_norm,mul_one,norm_sub_rev]
  exact cell_error hn d N

end PriceOfLocality.Chain
