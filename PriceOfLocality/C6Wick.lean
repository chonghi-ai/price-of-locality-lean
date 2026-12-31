import PriceOfLocality.EArc
import PriceOfLocality.FCov

/-! Finite Wick contraction without divisions by occupation probabilities. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset
variable {N : ℕ}

def mode (c : Bool) (i : Fin N) : Op N := if c then star (ann i) else ann i
def ph (c : Bool) (i x : Fin N) : ℂ := if c then star (coeff i x) else coeff i x
def occ (n : Fin N → ℝ) (c : Bool) (i : Fin N) : ℂ :=
  if c then n i else 1 - (n i:ℂ)
def op (c : Bool) (x : Fin N) : Op N := if c then star (site ann x) else site ann x

theorem op_modes (c : Bool) (x : Fin N) :
    op c x = ∑ i, ph c i x • mode c i := by
  cases c <;> simp [op,site,mode,ph,star_sum]

theorem par_op (c : Bool) (x : Fin N) : par (op c x) = - op c x := by
  cases c <;> simp [op,par_star,par_site]

theorem par_mode (c : Bool) (x : Fin N) : par (mode c x) = - mode c x := by
  cases c <;> simp [mode,par_star,par_ann]

theorem mode_anti (c d : Bool) (i j : Fin N) :
    mode c i * mode d j + mode d j * mode c i = if d ≠ c ∧ i = j then 1 else 0 := by
  cases c <;> cases d
  · simpa [mode] using ann_anti i j
  · simpa [mode] using ann_star_anti i j
  · simpa [mode,add_comm,eq_comm] using ann_star_anti j i
  · simpa [mode] using congrArg star (ann_anti j i)

theorem mode_shift (n : Fin N → ℝ) (c : Bool) (i : Fin N) (X : Op N) :
    ev (density n) (mode c i * X) = occ n c i * ev (density n) (deriv (mode c i) X) := by
  have hp : ev (density n) (par X * mode c i) = - ev (density n) (X * mode c i) := by
    rw [← ev_par n (par X * mode c i), par_mul, par_par, par_mode,mul_neg]
    simp [ev]
  rw [deriv, ev_sub,hp]
  cases c
  · simp only [mode, Bool.false_eq_true, ↓reduceIte, occ]
    linear_combination -(ev_cycle (block_shift n i) X)
  · simp only [mode, ↓reduceIte, occ]
    linear_combination -(ev_cycle (block_shift_star n i) X)

def contraction (n : Fin N → ℝ) (c : Bool) (x : Fin N) : Op N :=
  ∑ i, (ph c i x * occ n c i) • mode c i

theorem wick_left (n : Fin N → ℝ) (c : Bool) (x : Fin N) (X : Op N) :
    ev (density n) (op c x * X) = ev (density n) (deriv (contraction n c x) X) := by
  rw [op_modes, sum_mul, ev_sum, deriv, contraction, sum_mul,mul_sum,← sum_sub_distrib,ev_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc, ev_smul, mode_shift,smul_mul_assoc,mul_smul_comm,← smul_sub,
    ev_smul, mul_assoc,deriv]

theorem wick_anti (n : Fin N → ℝ) (c d : Bool) (x y : Fin N) :
    contraction n c x * op d y + op d y * contraction n c x =
    (if d = c then 0 else ∑ i, ph c i x * occ n c i * ph d i y) • (1 : Op N) := by
  rw [contraction,op_modes, bilinear_car (mode c) (mode d)
    (fun i => ph c i x * occ n c i) (fun i => ph d i y)]
  by_cases h : d = c
  · simp [mode_anti,h]
  simp [mode_anti,h,smul_ite,← sum_smul]

theorem wick_anti_ev (n : Fin N → ℝ) (c d : Bool) (x y : Fin N) :
    contraction n c x * op d y + op d y * contraction n c x =
    ev (density n) (op c x * op d y) • (1 : Op N) := by
  rw [wick_left, deriv, par_op, neg_mul, sub_neg_eq_add, wick_anti, ev_smul]
  simp [ev,trace_density]

theorem op_same (n : Fin N → ℝ) (c : Bool) (x y : Fin N) :
    ev (density n) (op c x * op c y) = 0 := by
  rw [wick_left, deriv, par_op, neg_mul, sub_neg_eq_add, wick_anti, if_pos rfl]
  simp [ev]

theorem wick_step (n : Fin N → ℝ) (c d : Bool) (x y : Fin N) (X : Op N) :
    deriv (contraction n c x) (op d y * X) =
      ev (density n) (op c x * op d y) • X - op d y * deriv (contraction n c x) X := by
  rw [← one_mul X] -- rewrite the scalar multiple using the CAR
  conv_rhs =>
    lhs
    rw [← smul_mul_assoc, ← wick_anti_ev]
  simp only [one_mul,deriv,par_mul,par_op]
  noncomm_ring

end PriceOfLocality.Chain
