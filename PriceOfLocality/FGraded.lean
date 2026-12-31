import PriceOfLocality.FParity
import PriceOfLocality.FJWScalar

/-! The graded derivative for unrestricted parity is a twisted commutator.
Its common kernel is scalar, in the concrete representation. -/
noncomputable section
namespace PriceOfLocality.RingCAR
variable {N : ℕ}

def deriv (a L : Op N) : Op N := a * L - par L * a

theorem deriv_homogeneous (a L : Op N) {s : ℂ} (h : par L = s • L) :
    deriv a L = a * L - s • (L*a) := by
  rw [deriv,h,Matrix.smul_mul]

theorem deriv_par {a L : Op N} (ha : par a = -a) (h : deriv a L = 0) :
    a * par L = L * a := by
  have h' := congrArg par (sub_eq_zero.mp h)
  simpa only [par_mul,par_par,ha,neg_mul,mul_neg,neg_inj] using h'

theorem deriv_scalar (L : Op N) (hu : ∀ i, deriv (ann i) L = 0)
    (hv : ∀ i, deriv (star (ann i)) L = 0) : ∃ z : ℂ, L = z • (1 : Op N) := by
  have hnum (i : Fin N) : L * (star (ann i) * ann i) = (star (ann i) * ann i) * L := by
    rw [mul_assoc (star (ann i)), sub_eq_zero.mp (hu i), ← mul_assoc,
      ← mul_assoc, deriv_par (par_cre i) (hv i)]
  have hpar : par L = L := by
    ext b c : 1
    rw [par,parityOp,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : b = c
    · subst c
      rw [mul_comm (signAll b),mul_assoc,signAll_sq,mul_one]
    · simp [number_commutes_diagonal L hnum b c h]
  exact ann_scalar L (fun i => by rw [sub_eq_zero.mp (hu i),hpar])
    (fun i => by rw [sub_eq_zero.mp (hv i),hpar])

theorem ev_par_cross (n : Fin N → ℝ) {a : Op N} (ha : par a = -a) (L : Op N) :
    ev (density n) (a * (star L * star a * par L)) =
    ev (density n) (a * (star (par L) * star a * L)) := by
  rw [← ev_par n (a * (star L * star a * par L))]
  simp only [par_mul,par_star,par_par,ha,star_neg,mul_neg,neg_mul,neg_neg]

theorem ev_par_quad (n : Fin N → ℝ) {a : Op N} (ha : par a = -a) (L : Op N) :
    ev (density n) ((a * star a) * (star (par L) * par L)) =
    ev (density n) ((a * star a) * (star L * L)) := by
  rw [← ev_par n ((a * star a) * (star L * L))]
  simp only [par_mul,par_star,ha,star_neg,neg_mul_neg]

end PriceOfLocality.RingCAR
