import PriceOfLocality.P6Station
import PriceOfLocality.FDFTOrtho

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

def mix (c : Fin N → Fin N → ℂ) (A : Fin N → Op N) (x : Fin N) :=
  ∑ i, c i x • A i

def ortho (c : Fin N → Fin N → ℂ) : Prop :=
  ∀ i j, ∑ x, star (c i x) * c j x = if i = j then 1 else 0

theorem ortho_star {c : Fin N → Fin N → ℂ} (h : ortho c) :
    ortho (fun i x => star (c i x)) := by
  intro i j
  simpa only [star_star,mul_comm (c i _),eq_comm (a:=j)] using h j i

theorem sandwich {c : Fin N → Fin N → ℂ} (h : ortho c) (A : Fin N → Op N) (ρ : Op N) :
    ∑ x, star (mix c A x) * ρ * mix c A x = ∑ i, star (A i) * ρ * A i := by
  simp only [mix, star_sum, star_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_comm (c i _) (star _), ← sum_smul,h _ i,ite_smul,one_smul,zero_smul]
  simp

theorem mix_diss {c : Fin N → Fin N → ℂ} (h : ortho c) (A : Fin N → Op N) (ρ : Op N) :
    ∑ x, diss (mix c A x) ρ = ∑ i, diss (A i) ρ := by
  have hs := sandwich (ortho_star h) (fun i => star (A i)) ρ
  have he (x : Fin N) : mix (fun i x => star (c i x)) (fun i => star (A i)) x =
      star (mix c A x) := by simp [mix,star_sum,star_smul]
  simp only [he,star_star] at hs
  have ha := sandwich h A 1
  simp only [mul_one] at ha
  simp only [diss,sum_sub_distrib,← smul_sum,sum_add_distrib,← sum_mul,← mul_sum,ha,hs]

theorem diss_scale (z : ℂ) (A ρ : Op N) :
    diss (z • A) ρ = ((Complex.normSq z : ℝ) : ℂ) • diss A ρ := by
  simp only [diss,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_sub,smul_add,
    Complex.normSq_eq_conj_mul_self,Complex.star_def]
  module

end PriceOfLocality.RingCAR
