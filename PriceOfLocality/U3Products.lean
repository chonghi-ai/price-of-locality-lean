import PriceOfLocality.LT02

/-! Positive real roots with multiplicities. Finite products in (6.11)–(6.12). -/
noncomputable section
namespace PriceOfLocality.U3

open Polynomial

def plusPoly (s : Multiset ℝ) : Polynomial ℝ :=
  (s.map fun z => C z - X).prod

def minusPoly (s : Multiset ℝ) : Polynomial ℝ :=
  (s.map fun z => C z + X).prod

def gamma (s : Multiset ℝ) (x : ℝ) : ℝ :=
  (plusPoly s).eval x ^ 2 + (minusPoly s).eval x ^ 2

def imbalance (s : Multiset ℝ) (x : ℝ) : ℝ :=
  (minusPoly s).eval x ^ 2 - (plusPoly s).eval x ^ 2

def occ (s : Multiset ℝ) (x : ℝ) : ℝ :=
  (plusPoly s).eval x ^ 2 / gamma s x

theorem plusPoly_eval (s : Multiset ℝ) (x : ℝ) :
    (plusPoly s).eval x = (s.map fun z => z - x).prod := by
  simp [plusPoly, eval_multiset_prod]

theorem minusPoly_eval (s : Multiset ℝ) (x : ℝ) :
    (minusPoly s).eval x = (s.map fun z => z + x).prod := by
  simp [minusPoly, eval_multiset_prod]

theorem linear_product_degree (f : ℝ → Polynomial ℝ) (hf : ∀ z, (f z).natDegree = 1)
    (s : Multiset ℝ) :
    (s.map f).prod ≠ 0 ∧ (s.map f).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz : f z ≠ 0 := ne_zero_of_natDegree_gt (show 0 < (f z).natDegree by rw [hf]; decide)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact ⟨mul_ne_zero hz ih.1, by rw [natDegree_mul hz ih.1, hf, ih.2, Nat.add_comm]⟩

theorem plusPoly_degree (s : Multiset ℝ) : (plusPoly s).natDegree = s.card := by
  apply (linear_product_degree (fun z => C z - X) _ s).2
  intro z
  change (C z - X).natDegree = 1
  rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]

theorem minusPoly_degree (s : Multiset ℝ) : (minusPoly s).natDegree = s.card := by
  apply (linear_product_degree (fun z => C z + X) _ s).2
  intro z
  change (C z + X).natDegree = 1
  rw [add_comm, natDegree_X_add_C]

theorem plusPoly_neg (s : Multiset ℝ) (x : ℝ) :
    (plusPoly s).eval (-x) = (minusPoly s).eval x := by
  simp [plusPoly_eval, minusPoly_eval]

theorem minusPoly_neg (s : Multiset ℝ) (x : ℝ) :
    (minusPoly s).eval (-x) = (plusPoly s).eval x := by
  simp [plusPoly_eval, minusPoly_eval, sub_eq_add_neg]

theorem gamma_even (s : Multiset ℝ) (x : ℝ) : gamma s (-x) = gamma s x := by
  rw [gamma, plusPoly_neg, minusPoly_neg, add_comm, gamma]

theorem imbalance_odd (s : Multiset ℝ) (x : ℝ) : imbalance s (-x) = -imbalance s x := by
  rw [imbalance, minusPoly_neg, plusPoly_neg, imbalance, neg_sub]

theorem gamma_nonneg (s : Multiset ℝ) (x : ℝ) : 0 ≤ gamma s x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

variable {s : Multiset ℝ} (hs : ∀ z ∈ s, 0 < z)
include hs

theorem minusPoly_pos {x : ℝ} (hx : 0 ≤ x) : 0 < (minusPoly s).eval x := by
  rw [minusPoly_eval]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_pos (add_pos_of_pos_of_nonneg hs.1 hx) (ih hs.2)

theorem gamma_pos (x : ℝ) : 0 < gamma s x := by
  have h : 0 < gamma s |x| :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (minusPoly_pos hs (abs_nonneg x)))
  rcases le_total 0 x with hx | hx
  · rwa [abs_of_nonneg hx] at h
  · rwa [abs_of_nonpos hx, gamma_even] at h

theorem occ_symm (x : ℝ) : occ s (-x) = 1 - occ s x := by
  rw [occ, occ, plusPoly_neg, gamma_even, div_eq_iff (gamma_pos hs x).ne', sub_mul,
    div_mul_cancel₀ _ (gamma_pos hs x).ne', one_mul, gamma]
  ring

theorem occ_at_root {z : ℝ} (hz : z ∈ s) : occ s z = 0 ∧ occ s (-z) = 1 := by
  have h : occ s z = 0 := by
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hz
    simp [occ, plusPoly_eval]
  exact ⟨h, by rw [occ_symm hs, h, sub_zero]⟩

end PriceOfLocality.U3
