import PriceOfLocality.P6Mix
import PriceOfLocality.FLocal

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset Fin.NatCast
variable {N m : ℕ} [NeZero N]

def ampl (u : Fin (m+1) → ℂ) (t : ℝ) := ∑ j, u j * wave (t * j.val)
def lin (u : Fin (m+1) → ℂ) (x : Fin N) : Op N :=
  ∑ j, u j • site ann (x + (j.val : Fin N))
def linRate (u : Fin (m+1) → ℂ) (t : ℝ) : ℝ := Complex.normSq (ampl u t)

theorem lin_local (u : Fin (m+1) → ℂ) (x : Fin N) :
    lin u x ∈ arcAlg m x ∧ star (lin u x) ∈ arcAlg m x := by
  simp only [lin,star_sum,star_smul]
  exact ⟨Subalgebra.sum_mem _ (fun j _ => (arcAlg m x).smul_mem
    (Algebra.subset_adjoin ⟨j,Or.inl rfl⟩) _),
    Subalgebra.sum_mem _ (fun j _ => (arcAlg m x).smul_mem
    (Algebra.subset_adjoin ⟨j,Or.inr rfl⟩) _)⟩

theorem lin_fourier (u : Fin (m+1) → ℂ) (x : Fin N) :
    lin u x = mix coeff (fun i => ampl u (angle i) • ann i) x := by
  simp only [lin,site,smul_sum,smul_smul,coeff_shift]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ampl,smul_smul,smul_sum,sum_smul]
  apply sum_congr rfl
  intro j _
  congr 1
  ring

theorem lin_diss (u : Fin (m+1) → ℂ) (ρ : Op N) :
    ∑ x : Fin N, diss (lin u x) ρ =
      ∑ i, (linRate u (angle i) : ℂ) • diss (ann i) ρ := by
  simp only [lin_fourier]
  rw [mix_diss (c:=coeff) coeff_ortho]
  simp only [diss_scale,linRate]

theorem lin_gain_diss (u : Fin (m+1) → ℂ) (ρ : Op N) :
    ∑ x : Fin N, diss (star (lin u x)) ρ =
      ∑ i, (linRate u (angle i) : ℂ) • diss (star (ann i)) ρ := by
  have h (x : Fin N) : star (lin u x) =
      mix (fun i x => star (coeff i x)) (fun i => star (ampl u (angle i)) • star (ann i)) x := by
    simp only [lin_fourier,mix,star_sum,star_smul]
  simp only [h]
  rw [mix_diss (ortho_star (c:=coeff) coeff_ortho)]
  simp only [diss_scale,linRate,Complex.star_def,Complex.normSq_conj]

theorem gain_ampl (v : Fin (m+1) → ℂ) (t : ℝ) :
    star (ampl (fun j => star (v j)) t) = ∑ j, v j * wave (-t * j.val) := by
  simp only [ampl, star_sum,star_mul,star_star,wave_star,neg_mul,mul_comm (wave _)]

end PriceOfLocality.RingCAR
