import PriceOfLocality.W6Entries

/-! Local compressions, with arbitrary distinct sites and complex test
vectors. The sign j−i agrees with C_ij = ω(cᵢ* cⱼ). -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter AddCircle Finset
open scoped InnerProductSpace

variable {n p : ℝ → ℝ}

theorem rayleigh_bound (T : WaveSpace →L[ℂ] WaveSpace) (u : WaveSpace) :
    |(⟪u,T u⟫_ℂ).re| ≤ ‖T‖ * ‖u‖^2 := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm u (T u)).trans
  apply (mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

theorem rayleigh_mem (hn : symbol n) (u : WaveSpace) :
    (⟪u,multiplier hn u⟫_ℂ).re ∈ Icc 0 (‖u‖^2) := by
  constructor
  · have hi := L2.integrable_inner (𝕜 := ℂ) u (multiplier hn u)
    rw [L2.inner_def]
    change 0 ≤ RCLike.re (∫ t, ⟪u t,(multiplier hn u) t⟫_ℂ ∂haar)
    rw [←integral_re hi]
    apply integral_nonneg_of_ae
    filter_upwards [multiplier_ae hn u] with t he
    change 0 ≤ (⟪u t,(multiplier hn u) t⟫_ℂ).re
    rw [he,RCLike.inner_apply,mul_assoc,Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re]
    exact mul_nonneg (momentum_mem hn t).1 (Complex.normSq_nonneg _)
  · apply (Complex.re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left ((mult_bound hn u).trans_eq (one_mul _)) (norm_nonneg u)

variable {k : ℕ} {x : Fin k → ℤ}

def packet (x : Fin k → ℤ) (f : Fin k → ℂ) := ∑ i, f i • plane (x i)

theorem packet_norm (hx : Function.Injective x) (f : Fin k → ℂ) :
    ‖packet x f‖^2 = ∑ i, Complex.normSq (f i) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_sum]
  change (RCLike.ofReal ‖packet x f‖:ℂ)^2 = _
  rw [←inner_self_eq_norm_sq_to_K,packet,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  simp only [inner_smul_left,inner_smul_right,plane_ortho,hx.eq_iff,mul_ite,mul_zero,mul_one,
    sum_ite_eq,Finset.mem_univ,if_true,Complex.normSq_eq_conj_mul_self,mul_comm (f i)]

theorem packet_form (x : Fin k → ℤ) (f : Fin k → ℂ) (T : WaveSpace →L[ℂ] WaveSpace) :
    ⟪packet x f,T (packet x f)⟫_ℂ =
      ∑ i, ∑ j, star (f i)*f j*⟪plane (x i), T (plane (x j))⟫_ℂ := by
  rw [packet,map_sum,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,inner_smul_left,inner_smul_right,Complex.star_def,mul_assoc]

theorem quad_mem (hn : symbol n) (hx : Function.Injective x) (f : Fin k → ℂ) :
    (∑ i, ∑ j, star (f i)*f j*four n (x j - x i)).re ∈ Icc 0 (∑ i, Complex.normSq (f i)) := by
  simpa only [packet_form,multiplier_entry,packet_norm hx] using rayleigh_mem hn (packet x f)

theorem quad_error (hn : symbol n) (hp : symbol p) (hx : Function.Injective x) (f : Fin k → ℂ) :
    |(∑ i, ∑ j, star (f i)*f j*(four n (x j - x i)-four p (x j - x i))).re| ≤
      chainError n p * ∑ i, Complex.normSq (f i) := by
  have h := (rayleigh_bound (multiplier hn - multiplier hp) (packet x f)).trans
    (mul_le_mul_of_nonneg_right (diff_bound hn hp) (sq_nonneg _))
  simpa only [packet_form,diff_entry,packet_norm hx] using h

end PriceOfLocality.Chain
