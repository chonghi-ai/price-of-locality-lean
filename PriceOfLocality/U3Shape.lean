import PriceOfLocality.U3Products

/-! Explicit shape, normalization factor, and exact degree accounting. -/
noncomputable section
namespace PriceOfLocality.U3

open Polynomial

def qPoly (s : Multiset ℝ) (b : ℝ) : Polynomial ℝ :=
  C (gamma s b)⁻¹ * ((plusPoly s)^2 + (minusPoly s)^2).comp (C b * X)

def oPoly (s : Multiset ℝ) (b : ℝ) : Polynomial ℝ :=
  C (2 * gamma s b)⁻¹ * ((minusPoly s)^2 - (plusPoly s)^2).comp (C b * X)

theorem qPoly_eval (s : Multiset ℝ) (b t : ℝ) :
    (qPoly s b).eval t = gamma s (b*t) / gamma s b := by
  rw [qPoly, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, eval_add, eval_pow, eval_pow,
    div_eq_mul_inv, mul_comm]
  rfl

theorem oPoly_eval (s : Multiset ℝ) (b t : ℝ) :
    (oPoly s b).eval t = imbalance s (b*t) / (2 * gamma s b) := by
  rw [oPoly, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_pow,
    imbalance, div_eq_mul_inv, mul_comm]

theorem poly_degrees (s : Multiset ℝ) (b : ℝ) :
    (qPoly s b).natDegree ≤ 2*s.card ∧ (oPoly s b).natDegree ≤ 2*s.card := by
  have hd : (C b * X).natDegree ≤ 1 := (natDegree_C_mul_le _ X).trans natDegree_X.le
  have h (p : Polynomial ℝ) (c : ℝ) (hp : p.natDegree ≤ 2*s.card) :
      (C c * p.comp (C b * X)).natDegree ≤ 2*s.card :=
    (natDegree_C_mul_le _ _).trans
      (natDegree_comp_le.trans ((Nat.mul_le_mul hp hd).trans (Nat.mul_one _).le))
  exact ⟨h _ _ ((natDegree_add_le _ _).trans
    (by simp [natDegree_pow, plusPoly_degree, minusPoly_degree])),
    h _ _ ((natDegree_sub_le _ _).trans
    (by simp [natDegree_pow, plusPoly_degree, minusPoly_degree]))⟩

variable {s : Multiset ℝ} (hs : ∀ z ∈ s, 0 < z)

include hs in
theorem qPoly_pos (b t : ℝ) : 0 < (qPoly s b).eval t := by
  rw [qPoly_eval]
  exact div_pos (gamma_pos hs _) (gamma_pos hs _)

include hs in
theorem poly_shape (b : ℝ) : Shape (2*s.card) (qPoly s b) (oPoly s b) := by
  obtain ⟨hQ, hO⟩ := poly_degrees s b
  refine ⟨hQ, hO, ?_, ?_, ?_⟩
  · intro t
    rw [qPoly_eval, qPoly_eval, mul_neg, gamma_even]
  · intro t
    rw [oPoly_eval, oPoly_eval, mul_neg, imbalance_odd, neg_div]
  · intro t _
    have hp := gamma_pos hs b
    rw [oPoly_eval, qPoly_eval, abs_div, abs_of_pos (by positivity : 0 < 2*gamma s b),
      ← div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_le, gamma, imbalance]
    constructor <;> linarith only [sq_nonneg ((plusPoly s).eval (b*t)),
      sq_nonneg ((minusPoly s).eval (b*t))]

include hs in
theorem centered_occupation (b t : ℝ) :
    (oPoly s b).eval t / (qPoly s b).eval t = 1/2 - occ s (b*t) := by
  have hp := gamma_pos hs b
  have ht := gamma_pos hs (b*t)
  rw [oPoly_eval, qPoly_eval, occ]
  field_simp
  rw [gamma, imbalance]
  ring

/-- With D positive the upper bound from minimality is strict even at k = 0. -/
theorem tail_length_strict {N : ℕ} (hN : 1 ≤ N) {h D : ℝ} (hh : 0 < h)
    (hD : 0 < D) (b : ℝ) :
    (U2.tailLength N b D h : ℝ) < 1/h * U2.threshold N b D := by
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ hh]
  cases hk : U2.tailLength N b D h with
  | zero =>
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
    have he : 1 ≤ max b (2*(N:ℝ)) / (2*N) :=
      (one_le_div (by positivity)).mpr (le_max_right _ _)
    rw [Nat.cast_zero, zero_mul]
    exact add_pos_of_nonneg_of_pos (Real.log_nonneg he) hD
  | succ j =>
    have hn : ¬ U2.tailLength N b D h ≤ j := by rw [hk]; exact Nat.not_succ_le_self j
    rw [U2.tailLength_le hh, not_le] at hn
    rw [Nat.cast_succ]
    exact hn

theorem core_products {N : ℕ} (hN : 1 ≤ N) {h D : ℝ} (hh : 0 < h) (hD : 0 < D) (b : ℝ) :
    let k := U2.tailLength N b D h
    let s := U2.coreZeros N k h
    (plusPoly s).natDegree = N+k ∧ (minusPoly s).natDegree = N+k ∧
    ((N+k:ℕ):ℝ) < N + 1/h * U2.threshold N b D ∧
    Shape (2*(N+k)) (qPoly s b) (oPoly s b) := by
  let k := U2.tailLength N b D h
  have hs : ∀ z ∈ U2.coreZeros N k h, 0 < z :=
    fun z hz => (U2.coreZ_positive hN k hh).trans_le (U2.coreZeros_lower hN k hh z hz)
  have he := U2.coreZeros_card N k h
  have hS := poly_shape hs b
  rw [he] at hS
  exact ⟨(plusPoly_degree _).trans he, (minusPoly_degree _).trans he,
    by rw [Nat.cast_add]; exact add_lt_add_right (tail_length_strict hN hh hD b) _, hS⟩

end PriceOfLocality.U3
