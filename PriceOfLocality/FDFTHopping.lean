import PriceOfLocality.FDFTOrtho

/-! The periodic nearest-neighbour hopping Hamiltonian is diagonal in the
momentum number operators. No commutation hypothesis is needed here. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset Fin.NatCast

variable {N : ℕ}

theorem site_parseval (a b : Fin N → Op N) :
    (∑ x, star (site a x) * site b x) = ∑ i, star (a i) * b i := by
  conv_lhs =>
    arg 2
    ext x
    rw [site, star_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [star_smul, smul_mul_assoc, ← mul_smul_comm, ← mul_sum, forward]

theorem site_successor [NeZero N] (a : Fin N → Op N) (x : Fin N) :
    site a (x+1) = site (fun i => wave (angle i) • a i) x := by
  apply sum_congr rfl
  intro i _
  have hc : coeff i (x + 1) = coeff i x * wave (angle i) := by
    simpa using coeff_shift i x 1
  rw [hc, smul_smul]

theorem hopping [NeZero N] (a : Fin N → Op N) :
    (∑ x, (star (site a x) * site a (x+1) + star (site a (x+1)) * site a x)) =
      ∑ i, ((2 * Real.cos (angle i) : ℝ) : ℂ) • (star (a i) * a i) := by
  simp only [site_successor, sum_add_distrib, site_parseval]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [star_smul, smul_mul_assoc, mul_smul_comm, ← add_smul, wave_sum]

end PriceOfLocality.RingCAR
