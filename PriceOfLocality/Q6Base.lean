import PriceOfLocality.C6Wick
import Mathlib.Analysis.Matrix.Order

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℂ
def valid (ρ : Op k) := ρ.PosSemidef ∧ ρ.trace = 1 ∧ par ρ = ρ
def effect (X : Op k) := X.PosSemidef ∧ (1-X).PosSemidef
def car (a : Op k) := par a = -a ∧ a*a = 0 ∧ a*star a + star a*a = 1
def shift (a ρ : Op k) (r : ℝ) :=
  (1-(r:ℂ)) • (a*ρ) = (r:ℂ) • (ρ*a)

theorem ps_real {r : ℝ} (h : 0 ≤ r) : 0 ≤ (r:ℂ) := Complex.nonneg_iff.mpr ⟨h,rfl⟩

theorem valid_density {n : Fin k → ℝ} (h : ∀ i, n i ∈ Set.Icc (0:ℝ) 1) :
    valid (density n) :=
  ⟨PosSemidef.diagonal (fun i => ps_real (weight_nonneg h i)), trace_density n, par_diag _⟩

theorem trace_pos_pair {X Y : Op k} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (ev X Y).re := by
  open scoped MatrixOrder in
    obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  rw [ev,← mul_assoc,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same B).trace_nonneg).1

theorem interval_ev {ρ X : Op k} (h : valid ρ) (hx : effect X) :
    (ev ρ X).re ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨trace_pos_pair h.1 hx.1,?_⟩
  have hh := trace_pos_pair h.1 hx.2
  rwa [ev_sub,show ev ρ 1 = 1 by rw [ev,mul_one,h.2.1],Complex.sub_re, Complex.one_re,
    sub_nonneg] at hh

theorem car.starred {a : Op k} (h : car a) : car (star a) := by
  refine ⟨by rw [par_star,h.1,star_neg],by rw [← Matrix.star_mul,h.2.1,star_zero],?_⟩
  rw [star_star,add_comm,h.2.2]

theorem car.cube {a : Op k} (h : car a) : a * star a * a = a := by
  rw [eq_sub_of_add_eq h.2.2,sub_mul,one_mul,mul_assoc,h.2.1,mul_zero,sub_zero]

theorem car.prod {a : Op k} (h : car a) : effect (star a * a) := by
  rw [effect,← eq_sub_of_add_eq h.2.2]
  exact ⟨posSemidef_conjTranspose_mul_self _,posSemidef_self_mul_conjTranspose _⟩

theorem observe {ρ X : Op k} (h : valid ρ) : ev ρ (par X) = ev ρ X := by
  have eq := h.2.2
  have hc : parityOp k * ρ = ρ * parityOp k := by
    apply_fun (· * parityOp k) at eq
    rwa [par,mul_assoc,parity_sq,mul_one] at eq
  rw [par,ev_comm hc,← mul_assoc,parity_sq,one_mul]

theorem shift_ev {ρ a : Op k} {r : ℝ} (h : valid ρ) (ha : par a = -a)
    (hr : shift a ρ r) (X : Op k) :
    ev ρ (a * X) = (1-(r:ℂ)) * ev ρ (RingCAR.deriv a X) := by
  have hp : ev ρ (par X * a) = -ev ρ (X*a) := by
    rw [← observe h (X := par X * a),par_mul,par_par,ha,mul_neg]
    simp [ev]
  rw [RingCAR.deriv,ev_sub,hp]
  linear_combination -(ev_cycle hr X)

theorem shift_star {ρ a : Op k} {r : ℝ} (h : valid ρ) (hr : shift a ρ r) :
    shift (star a) ρ (1-r) := by
  have eq : star ρ = ρ := h.1.1.eq
  unfold shift at *
  simpa only [star_smul,Matrix.star_mul,star_sub,star_one,eq,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel] using congrArg star hr.symm


end PriceOfLocality.Marginal
