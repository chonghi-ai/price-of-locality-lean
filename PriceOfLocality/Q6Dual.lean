import PriceOfLocality.Q6Base

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Sum of singular values, in the Hermitian case. -/
def traceNorm (h : A.IsHermitian) := ∑ i, |h.eigenvalues i|

/-- Largest singular value, with the empty matrix assigned zero. -/
def opNorm (h : A.IsHermitian) : ℝ :=
  (insert 0 (Finset.univ.image (fun i => |h.eigenvalues i|))).max' (insert_nonempty _ _)

theorem opNorm_le (h : A.IsHermitian) (d : ℝ) :
    opNorm h ≤ d ↔ 0 ≤ d ∧ ∀ i, |h.eigenvalues i| ≤ d := by
  simp [opNorm,max'_le_iff]

theorem trace_dim (h : A.IsHermitian) :
    traceNorm h ≤ (Fintype.card ι:ℝ) * opNorm h := by
  have b := ((opNorm_le h _).mp le_rfl).2
  simpa using sum_le_sum (s := Finset.univ) (fun i _ => b i)

theorem test_repr {A : Op k} (h : A.IsHermitian) (X : Op k) :
    (ev A X).re =
      ∑ i, h.eigenvalues i * ((star h.eigenvectorUnitary.val * X * h.eigenvectorUnitary.val) i i).re := by
  unfold ev
  conv_lhs => rw [h.spectral_theorem,Unitary.conjStarAlgAut_apply]
  rw [mul_assoc _ (diagonal _) _,mul_assoc,trace_mul_comm h.eigenvectorUnitary.val,
    mul_assoc, mul_assoc,← mul_assoc (star h.eigenvectorUnitary.val)]
  simp [trace,diagonal_mul,Complex.re_sum]

theorem test_bound {A : Op k} (h : A.IsHermitian) (ht : A.trace = 0)
    {X : Op k} (hx : effect X) : 2*|(ev A X).re| ≤ traceNorm h := by
  let U := h.eigenvectorUnitary
  let y (i : Config k) := ((star U.val * X * U.val) i i).re
  have lo (i : Config k) : 0 ≤ y i :=
    (Complex.nonneg_iff.mp ((hx.1.conjTranspose_mul_mul_same U.val).diag_nonneg (i := i))).1
  have hi (i : Config k) : y i ≤ 1 := by
    have e := hx.2.conjTranspose_mul_mul_same U.val
    rw [← Matrix.star_eq_conjTranspose,mul_sub,mul_one,sub_mul,Unitary.coe_star_mul_self] at e
    have r := (Complex.nonneg_iff.mp (e.diag_nonneg (i := i))).1
    rwa [sub_apply,one_apply_eq,Complex.sub_re,Complex.one_re,sub_nonneg] at r
  have z : ∑ i, h.eigenvalues i = 0 := by
    rw [h.trace_eq_sum_eigenvalues] at ht
    simpa [Complex.re_sum] using congrArg Complex.re ht
  rw [test_repr h,← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,Finset.mul_sum]
  conv_lhs => arg 1; rw [← sub_zero (∑ _, _), ← z, ← sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  change |2*(h.eigenvalues i * y i)-h.eigenvalues i| ≤ _
  rw [show 2*(h.eigenvalues i * y i)-h.eigenvalues i = h.eigenvalues i*(2*y i-1) by ring,
    abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [lo i,hi i]))

theorem test_exists {A : Op k} (h : A.IsHermitian) (ht : A.trace = 0) :
    ∃ X : Op k, effect X ∧ traceNorm h = 2*(ev A X).re := by
  let p (i : Config k) : ℝ := if 0 ≤ h.eigenvalues i then 1 else 0
  let U := h.eigenvectorUnitary
  let D := diagonal fun i => (p i:ℂ)
  let X := U.val * D * star U.val
  have hp (i : Config k) : p i ∈ Set.Icc (0:ℝ) 1 := by unfold p; split <;> simp
  have hd : D.PosSemidef := PosSemidef.diagonal fun i => ps_real (hp i).1
  have he : (1-D).PosSemidef := by
    rw [show (1:Op k)-D = diagonal (fun i => ((1-p i:ℝ):ℂ)) by
      ext i j; by_cases h : i = j <;> simp [D,h]]
    exact PosSemidef.diagonal fun i => ps_real (sub_nonneg.mpr (hp i).2)
  refine ⟨X,⟨hd.mul_mul_conjTranspose_same _,?_⟩,?_⟩
  · have e := he.mul_mul_conjTranspose_same U.val
    simpa only [← Matrix.star_eq_conjTranspose,mul_sub,mul_one,sub_mul,
      show U.val * star U.val = 1 from U.2.2] using e
  have ex : star U.val * X * U.val = D := by
    rw [show X = _ from rfl,← mul_assoc,← mul_assoc,Unitary.coe_star_mul_self,
      one_mul,mul_assoc,Unitary.coe_star_mul_self,mul_one]
  have z : ∑ i, h.eigenvalues i = 0 := by
    rw [h.trace_eq_sum_eigenvalues] at ht
    simpa [Complex.re_sum] using congrArg Complex.re ht
  rw [test_repr h,ex,Finset.mul_sum]
  conv_rhs => rw [← sub_zero (∑ _, _), ← z, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h0 : 0 ≤ h.eigenvalues i
  · simp [D,p,h0,abs_of_nonneg h0]; ring
  · simp [D,p,h0,abs_of_neg (not_le.mp h0)]


end PriceOfLocality.Marginal
