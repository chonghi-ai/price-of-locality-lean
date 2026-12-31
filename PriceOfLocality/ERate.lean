import PriceOfLocality.FGraded
import PriceOfLocality.FFaith

/-! In the two occupation blocks of one mode the weights of corresponding
entries are related by block_shift. Trace cycling exchanges those blocks.
Parity invariance permits an unrestricted jump, with both cross terms cancelling. -/
noncomputable section
namespace PriceOfLocality.RingCAR
variable {N : ℕ}

theorem shifted_square (n : Fin N → ℝ) {a : Op N} (ha : par a = -a)
    {r t : ℂ} (h : r • (a * density n) = t • (density n * a)) (L : Op N) :
    r * ev (density n) (star (deriv a L) * deriv a L) =
      r * ev (density n) (star L * (star a * a) * L)
      - r * ev (density n) (star a * (star (par L) * a * L))
      - t * ev (density n) (a * (star (par L) * star a * L))
      + t * ev (density n) ((a * star a) * (star L * L)) := by
  have he : star (deriv a L) * deriv a L =
      star L * (star a * a) * L - star a * (star (par L) * a * L)
      - (star L * star a * par L) * a + (star a * (star (par L) * par L)) * a := by
    simp only [deriv,star_sub,star_mul]
    noncomm_ring
  rw [he, ev_add,ev_sub,ev_sub,mul_add,mul_sub,mul_sub,ev_cycle h, ev_cycle h,
    ev_par_cross n ha, ← mul_assoc a (star a), ev_par_quad n ha]

theorem adjD_number (n : Fin N → ℝ) (L : Op N) (i : Fin N) :
    ev (density n) (adjD L (star (ann i) * ann i)) =
    ev (density n) (star L * (star (ann i) * ann i) * L) -
    ev (density n) ((star (ann i) * ann i) * (star L * L)) := by
  rw [adjD,ev_sub,ev_smul,ev_add,ev_comm (number_comm n i)]
  ring

/-- Equation (3.5), extended by parity to general finite matrices. -/
theorem commutators (n : Fin N → ℝ) (L : Op N) (i : Fin N) :
    ev (density n) (adjD L (star (ann i) * ann i)) =
      (1-(n i : ℂ)) * ev (density n) (star (deriv (ann i) L) * deriv (ann i) L)
      - (n i : ℂ) * ev (density n)
        (star (deriv (star (ann i)) L) * deriv (star (ann i)) L) := by
  have e := ann_star_anti i i
  rw [if_pos rfl] at e
  rw [adjD_number, shifted_square n (par_ann i) (block_shift n i),
    shifted_square n (par_cre i) (block_shift_star n i), star_star,
    eq_sub_of_add_eq e]
  simp only [sub_mul,one_mul,mul_sub,mul_one,ev_sub]
  ring

theorem rate_real (n : Fin N → ℝ) (L : Op N) (i : Fin N) :
    (ev (density n) (adjD L (star (ann i) * ann i))).re =
    (1-n i) * square (density n) (deriv (ann i) L)
      - n i * square (density n) (deriv (star (ann i)) L) := by
  rw [commutators,ev_square,ev_square]
  simp [Complex.mul_re]

end PriceOfLocality.RingCAR
