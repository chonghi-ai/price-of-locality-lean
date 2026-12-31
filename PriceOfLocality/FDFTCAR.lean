import PriceOfLocality.FDFTOrtho

/-! The position family satisfies the same canonical anticommutation relations. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset

variable {N : ℕ}

theorem bilinear_car (a b : Fin N → Op N) (c d : Fin N → ℂ) :
    (∑ i, c i • a i) * (∑ j, d j • b j) + (∑ j, d j • b j) * (∑ i, c i • a i) =
    ∑ i, ∑ j, (c i * d j) • (a i * b j + b j * a i) := by
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_add]

theorem site_aa (a : Fin N → Op N)
    (haa : ∀ i j, a i * a j + a j * a i = 0) (x y : Fin N) :
    site a x * site a y + site a y * site a x = 0 := by
  unfold site
  rw [bilinear_car a a (fun i => coeff i x) (fun i => coeff i y)]
  simp [haa]

theorem site_ac (a : Fin N → Op N)
    (hac : ∀ i j, a i * star (a j) + star (a j) * a i = if i = j then 1 else 0)
    (x y : Fin N) :
    site a x * star (site a y) + star (site a y) * site a x = if x = y then 1 else 0 := by
  unfold site
  simp only [star_sum, star_smul]
  rw [bilinear_car a (fun i => star (a i)) (fun i => coeff i x) (fun i => star (coeff i y))]
  have hxy : (∑ i, coeff i x * star (coeff i y)) = if x = y then (1:ℂ) else 0 := by
    refine Eq.trans ?_ ((coeff_ortho y x).trans (by simp only [eq_comm (a := x)]))
    apply sum_congr rfl
    intro i _
    rw [mul_comm, coeff_swap i y, coeff_swap i x]
  simp only [hac, smul_ite, smul_zero, sum_ite_eq, mem_univ, if_true, ← sum_smul, hxy]
  simp

end PriceOfLocality.RingCAR
