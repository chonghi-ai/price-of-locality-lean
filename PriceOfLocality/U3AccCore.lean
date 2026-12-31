import PriceOfLocality.U3AccParams

/-! Conversion of finite products to occupations, and the core estimate.
The logarithmic formula is used only at strictly positive products. -/
noncomputable section
namespace PriceOfLocality.U3
open Real

theorem edge_ratio (s : Multiset ℝ) (x : ℝ) :
    U2.edgeProduct s x = (plusPoly s).eval x ^ 2 / (minusPoly s).eval x ^ 2 := by
  rw [U2.edgeProduct, plusPoly_eval, minusPoly_eval]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons, ih]
    rw [div_pow, mul_pow, mul_pow, div_mul_div_comm]

theorem edge_occupation {s : Multiset ℝ} {x : ℝ} (hs : ∀ z ∈ s, 0 < z) (hx : 0 ≤ x) :
    occ s x = U2.edgeProduct s x / (1+U2.edgeProduct s x) := by
  have hm := minusPoly_pos hs hx
  have hp := sq_pos_of_pos (minusPoly_pos hs hx)
  have hc : 0 < (plusPoly s).eval x ^ 2 + (minusPoly s).eval x ^ 2 := gamma_pos hs x
  have hj : 0 < 1 + (plusPoly s).eval x ^ 2 / (minusPoly s).eval x ^ 2 := by positivity
  rw [occ, gamma, edge_ratio]
  field_simp
  ring

theorem core_accuracy {h δ : ℝ} (hh : 0 < h) (hd : 0 < δ) (k : ℕ)
    {x : ℝ} (hx : 0 ≤ x) (hxZ : x < U2.coreZ (coreSize h δ) k h) :
    |occ (U2.coreZeros (coreSize h δ) k h) x - U2.occupation (2*x)| ≤ δ := by
  let s := U2.coreZeros (coreSize h δ) k h
  have hl := U2.coreZeros_lower (coreSize_one h δ) k hh
  have hs : ∀ z ∈ s, 0 < z := fun z hz => (hx.trans_lt hxZ).trans_le (hl z hz)
  have hp := (U2.edge_sum hx hxZ hl).1
  have he : occ s x = U2.occupation (U2.ell s x) := by
    change 0 < U2.edgeProduct s x at hp
    rw [edge_occupation hs hx, U2.occupation, U2.ell, exp_neg, exp_log hp]
    field_simp
    ring
  rw [he]
  exact (U2.edge_error hl (U2.coreZeros_recip (coreSize_one h δ) k hh) hx hxZ).trans
    (coreSize_control hd (U2.coreZ_lower _ _ hh))

/-- An upper ratio bound converts to an occupation bound also at a root. -/
theorem outer_accuracy {s : Multiset ℝ} {x Z δ : ℝ} (hs : ∀ z ∈ s, 0 < z)
    (hz : 0 < Z) (hx : Z ≤ x) (hb : exp (-Z) ≤ δ) (hu : δ < 1)
    (hr : U2.edgeProduct s x ≤ δ/(1-δ)) :
    |occ s x - U2.occupation (2*x)| ≤ δ := by
  have hxp := hz.trans_le hx
  have ho : 0 ≤ occ s x := div_nonneg (sq_nonneg _) (gamma_nonneg _ _)
  have hf : 0 ≤ U2.occupation (2*x) := by unfold U2.occupation; positivity
  have hf' : U2.occupation (2*x) ≤ δ := by
    refine le_trans ?_ hb
    rw [U2.occupation, exp_neg, inv_le_inv₀ (by positivity) (exp_pos Z)]
    exact le_add_of_nonneg_of_le zero_le_one (exp_le_exp.mpr (by linarith))
  have ho' : occ s x ≤ δ := by
    have hp : 0 ≤ U2.edgeProduct s x := by
      rw [edge_ratio]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [edge_occupation hs hxp.le, div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (sub_pos.mpr hu)] at hr
    linarith only [hr]
  rw [abs_le]
  constructor <;> linarith only [ho,hf,hf',ho']

theorem occupation_symm (x : ℝ) :
    U2.occupation (2*(-x)) = 1 - U2.occupation (2*x) := by
  rw [U2.occupation, U2.occupation, mul_neg,exp_neg]
  field_simp
  ring

theorem occupation_target (b t : ℝ) :
    target b t = 1/2 - U2.occupation (2*(b*t)) := by
  rw [target, U2.occupation, tanh_eq, exp_neg,two_mul (b*t),exp_add]
  field_simp
  ring

theorem feasible_of_accuracy {N k : ℕ} (hN : 1 ≤ N) {h b δ : ℝ} (hh : 0 < h)
    (hb : 1 ≤ b) (he : ∀ x : ℝ, |x| ≤ b →
      |occ (U2.coreZeros N k h) x - U2.occupation (2*x)| ≤ δ) :
    let s := U2.coreZeros N k h
    PolFeasible (2*(N+k)) δ b (qPoly s b) (oPoly s b) := by
  let s := U2.coreZeros N k h
  have hs : ∀ z ∈ s, 0 < z := fun z hz =>
    (U2.coreZ_positive hN k hh).trans_le (U2.coreZeros_lower hN k hh z hz)
  have hS := poly_shape hs b
  rw [show s.card = N+k from U2.coreZeros_card N k h] at hS
  refine ⟨hS, fun t _ => qPoly_pos hs b t, ?_⟩
  intro t ht
  rw [centered_occupation hs, occupation_target, sub_sub_sub_cancel_left, abs_sub_comm]
  apply he
  have hp := zero_le_one.trans hb
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (abs_le.mpr ht)

end PriceOfLocality.U3
