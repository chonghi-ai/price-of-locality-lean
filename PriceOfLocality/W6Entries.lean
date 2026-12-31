import PriceOfLocality.W6Multiply

/-! The position-space matrix in the complete Fourier basis is the
two-point function with displacement j−i. -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter AddCircle RingCAR
open scoped InnerProductSpace

variable {n p : ℝ → ℝ}

def plane (j : ℤ) : WaveSpace := fourierLp 2 j

theorem circle_wave (x : ℝ) (j : ℤ) : fourier j (x:Momentum) = charW j x := by
  rw [fourier_coe_apply,wave_char]
  push_cast
  congr 1
  have h : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp
where
  wave_char : charW j x = Complex.exp (((x*j:ℝ):ℂ)*Complex.I) := rfl

theorem coeff_integral (hn : symbol n) (d : ℤ) :
    (∫ t, (momentum n t:ℂ) * fourier d t ∂haar) = four n d := by
  rw [haar,integral_haarAddCircle,←AddCircle.intervalIntegral_preimage (2*π) (-π),
    show -π+2*π=π by ring,four,Complex.real_smul,Complex.ofReal_inv]
  simp only [circle_wave,momentum_coe hn]

theorem multiplier_entry (hn : symbol n) (i j : ℤ) :
    ⟪plane i,multiplier hn (plane j)⟫_ℂ = four n (j-i) := by
  rw [L2.inner_def,← coeff_integral hn]
  apply integral_congr_ae
  filter_upwards [multiplier_ae hn (plane j),coeFn_fourierLp (T := 2*π) 2 i,
    coeFn_fourierLp (T := 2*π) 2 j] with t he hi hj
  rw [RCLike.inner_apply,he,plane,plane,hi,hj,sub_eq_add_neg,fourier_add,fourier_neg,mul_assoc]

theorem diff_entry (hn : symbol n) (hp : symbol p) (i j : ℤ) :
    ⟪plane i,(multiplier hn - multiplier hp) (plane j)⟫_ℂ = four n (j-i)-four p (j-i) := by
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,multiplier_entry,multiplier_entry]

theorem plane_ortho (i j : ℤ) : ⟪plane i,plane j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_fourier i j

theorem plane_basis : ⇑(@fourierBasis (2*π) momentum_period) = plane :=
  coe_fourierBasis

end PriceOfLocality.Chain
