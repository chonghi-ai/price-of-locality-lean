import PriceOfLocality.U3

/-! A discrete estimate for (6.14). The right-endpoint sum of positive parts
is bounded by the area of a triangle via telescoping squares. -/
noncomputable section
namespace PriceOfLocality.U3
open Real Finset

theorem cost_log_product {s : Multiset ℝ} {b : ℝ} (hs : ∀ z ∈ s, 0 < z)
    (hb : 0 < b) :
    0 < gapProduct s b ∧
      log (1 / gapProduct s b) = 2 * (s.map fun z => log (1+b/z)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [gapProduct]
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    obtain ⟨hp,he⟩ := ih hs.2
    have hz := hs.1
    have ht : 0 < 1 + b/z := by positivity
    have hf : 0 < 1 / (1+b/z)^2 := by positivity
    have hx : gapProduct (z ::ₘ s) b = (1 / (1+b/z)^2) * gapProduct s b := by
      simp [gapProduct]
    rw [hx, Multiset.map_cons, Multiset.sum_cons]
    refine ⟨mul_pos hf hp, ?_⟩
    rw [one_div, log_inv, log_mul hf.ne' hp.ne', one_div, log_inv, log_pow]
    rw [one_div, log_inv] at he
    push_cast
    linarith

theorem cost_log_single {b Z : ℝ} (hb : 1 ≤ b) (hz : 1 ≤ Z) (u : ℝ) :
    log (1 + b / (Z * exp u)) ≤ 1 + max (log b - u) 0 := by
  have hp := zero_lt_one.trans_le hb
  have hZ := zero_lt_one.trans_le hz
  have h₁ : b / (Z * exp u) ≤ exp (max (log b - u) 0) := by
    refine le_trans ?_ (exp_le_exp.mpr (le_max_left _ _))
    rw [exp_sub, exp_log hp]
    exact div_le_div_of_nonneg_left hp.le (exp_pos _) (le_mul_of_one_le_left (exp_pos _).le hz)
  have h₂ := one_le_exp_iff.mpr (le_max_right (log b - u) 0)
  apply (log_le_iff_le_exp (by positivity : 0 < 1 + b / (Z * exp u))).mpr
  rw [exp_add]
  exact (add_le_add h₂ h₁).trans (by
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (exp_pos _).le)

theorem cost_triangle_step (y : ℝ) {h : ℝ} (hh : 0 < h) :
    2*h*max (y-h) 0 + (max (y-h) 0)^2 ≤ (max y 0)^2 := by
  rcases le_total (y-h) 0 with hx|hx
  · rw [max_eq_right hx]
    nlinarith only [sq_nonneg (max y 0)]
  · rw [max_eq_left hx, max_eq_left (by linarith : 0 ≤ y)]
    nlinarith only [sq_nonneg h]

theorem cost_triangle {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (k : ℕ) :
    2 * (∑ j ∈ range k, max (L-((j:ℝ)+1)*h) 0) ≤ (1/h)*L^2 := by
  have hs (n : ℕ) : 2*h * (∑ j ∈ range n, max (L-((j:ℝ)+1)*h) 0) +
      (max (L-(n:ℝ)*h) 0)^2 ≤ L^2 := by
    induction n with
    | zero => simp [max_eq_left hL]
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have ht := cost_triangle_step (L-n*h) hh
      rw [show L-n*h-h = L-((n:ℝ)+1)*h by ring] at ht
      linarith only [ih,ht]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hh]
  linarith only [hs k, sq_nonneg (max (L-(k:ℝ)*h) 0)]

theorem cost_grid {N k : ℕ} (hN : 1 ≤ N) {h b : ℝ} (hh : 0 < h) (hb : 1 ≤ b) :
    log (1 / gap (qPoly (U2.coreZeros N k h) b)) ≤
      (1/h)*(log b)^2 + 2*N*(1+log b) + 2*k := by
  let s := U2.coreZeros N k h
  let Z := U2.coreZ N k h
  have hs : ∀ z ∈ s, 0 < z := fun z hz =>
    (U2.coreZ_positive hN k hh).trans_le (U2.coreZeros_lower hN k hh z hz)
  have hZ : 1 ≤ Z := by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    unfold Z
    linarith only [this,U2.coreZ_lower N k hh]
  have hp := zero_lt_one.trans_le hb
  obtain ⟨he,_,hg,hg'⟩ := gap_formula hs hp.le
  rw [← he] at hg'
  have hle := Real.log_le_log (one_div_pos.mpr (hg.trans_le hg'))
    (one_div_le_one_div_of_le hg hg')
  rw [(cost_log_product hs hp).2] at hle
  refine hle.trans ?_
  unfold s
  rw [U2.coreZeros,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,
    Multiset.sum_replicate,nsmul_eq_mul,Multiset.map_map,← Finset.sum_eq_multiset_sum]
  have hc := cost_log_single hb hZ 0
  rw [exp_zero, mul_one,sub_zero,max_eq_left (log_nonneg hb)] at hc
  have ht : (∑ j ∈ range k, log (1+b/(Z*exp (((j:ℝ)+1)*h)))) ≤
      ∑ j ∈ range k, (1 + max (log b-((j:ℝ)+1)*h) 0) :=
    sum_le_sum (fun j _ => cost_log_single hb hZ _)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at ht
  simp only [Function.comp_apply]
  unfold Z at hc ht
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N),
    ht, cost_triangle (log_nonneg hb) hh k]

end PriceOfLocality.U3
