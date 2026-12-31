import PriceOfLocality.C6Amps

/-! Summing translated bilinears on the ring, before any infinite-volume operation. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Fin.CommRing

variable {N m : ℕ} [NeZero N]

def bilinear (x : Fin N) (d : ℤ) : Op N :=
  star (site ann x) * site ann (x + (d:Fin N))

theorem shift_int (i x : Fin N) (d : ℤ) :
    coeff i (x + (d:Fin N)) = coeff i x * charW d (angle i) := by
  simpa only [Fin.cast_val_eq_self,charW_fin] using coeff_shift i x (d:Fin N).val

theorem modes_sum (d : ℤ) :
    ∑ x : Fin N, bilinear x d =
      ∑ i : Fin N, charW d (angle i) • (star (ann i) * ann i) := by
  have h (x : Fin N) : bilinear x d = ∑ i : Fin N,
      charW d (angle i) • ((coeff i x • star (site ann x)) * ann i) := by
    rw [bilinear,show site ann (x+(d:Fin N)) = ∑ i, coeff i (x+(d:Fin N)) • ann i from rfl,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [shift_int,mul_comm (coeff i x),Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  simp only [h]
  rw [sum_comm]
  simp only [← smul_sum,← sum_mul,forward_star]

omit [NeZero N] in
theorem dissip_sum {ι : Type} (L : Op N) (s : Finset ι) (X : ι → Op N) :
    adjD L (∑ i ∈ s, X i) = ∑ i ∈ s, adjD L (X i) := by
  simp only [adjD,mul_sum,sum_mul,sum_sub_distrib,← smul_sum,sum_add_distrib]

omit [NeZero N] in
theorem dissip_smul (L X : Op N) (z : ℂ) : adjD L (z • X) = z • adjD L X := by
  simp only [adjD,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_add,smul_comm z (1/2:ℂ)]

theorem ring_S (p : Fin N → ℝ) (hm : m < N) {x₀ : Fin N} {L : Op N}
    (hl : L ∈ arcAlg m x₀) (d : ℤ) :
    ∑ x : Fin N, ev (density p) (adjD L (bilinear x d)) =
      fMom (fun i => gain m p x₀ L (angle i)*(1-p i)-loss m p x₀ L (angle i)*p i) d := by
  rw [← ev_sum,← dissip_sum,modes_sum,dissip_sum,ev_sum,fMom,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [dissip_smul,ev_smul,← rate_identity p hm hl i]
  have h : (N:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp

theorem ring_T (p : Fin N → ℝ) (H : Op N) (d : ℤ) :
    ∑ x : Fin N, ev (density p) (H * bilinear x d - bilinear x d * H) = 0 := by
  rw [← ev_sum,sum_sub_distrib,← mul_sum,← sum_mul,modes_sum,mul_sum,sum_mul,ev_sub,ev_sum,ev_sum]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_smul,ev_comm (number_comm p i)]

omit [NeZero N] in
theorem dissip_zero {L X : Op N} (h : X*L = L*X) (hh : X*star L = star L*X) :
    adjD L X = 0 := by
  rw [adjD,← mul_assoc X,hh,mul_assoc,h,← mul_assoc,← two_smul ℂ,
    smul_smul,div_mul_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0),one_smul,sub_self]

omit [NeZero N] in
theorem scalar_dissip (z : ℂ) (X : Op N) : adjD (z • (1 : Op N)) X = 0 :=
  dissip_zero (by simp) (by simp)

end PriceOfLocality.Chain
