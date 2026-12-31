import PriceOfLocality.U3ExactIntegral

/-! Finite denominator cost (6.13), retaining all geometric nodes and
counting the additional copies of the first one with multiplicity. -/
noncomputable section
namespace PriceOfLocality.U3
open Real Finset

theorem logWeight_product {N k : ℕ} (hN : 1 ≤ N) {h b : ℝ} (hh : 0 < h) (hb : 1 ≤ b) :
    let L := log (max b (2*(N:ℝ))/(2*N))
    log (1 / gap (qPoly (U2.coreZeros N k h) b)) ≤
      2 * ((N:ℝ)-1) * logWeight L +
        2 * (∑ j ∈ range (k+1), logWeight (L-(j:ℝ)*h)) := by
  let s := U2.coreZeros N k h
  let Z := U2.coreZ N k h
  let L := log (max b (2*(N:ℝ))/(2*N))
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hp := zero_lt_one.trans_le hb
  have hZ := U2.coreZ_positive hN k hh
  have hs : ∀ z ∈ s, 0 < z := fun z hz =>
    hZ.trans_le (U2.coreZeros_lower hN k hh z hz)
  have hmax := hp.trans_le (le_max_left b (2*(N:ℝ)))
  have hterm (u : ℝ) : log (1+b/(Z*exp u)) ≤ logWeight (L-u) := by
    have hz : 0 < Z := hZ
    unfold logWeight L
    rw [exp_sub, exp_log (by positivity), div_div]
    apply log_le_log (by positivity)
    apply add_le_add_right
    exact (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity : 0 ≤ Z*exp u)).trans
      (div_le_div_of_nonneg_left hmax.le (by positivity)
        (mul_le_mul_of_nonneg_right (U2.coreZ_lower N k hh) (exp_pos u).le))
  have hc := hterm 0
  rw [exp_zero, mul_one,sub_zero] at hc
  have ht : (∑ j ∈ range k, log (1+b/(Z*exp (((j:ℝ)+1)*h)))) ≤
      ∑ j ∈ range k, logWeight (L-((j:ℝ)+1)*h) := sum_le_sum (fun j _ => hterm _)
  obtain ⟨he,_,hg,hg'⟩ := gap_formula hs hp.le
  rw [← he] at hg'
  have hle := Real.log_le_log (one_div_pos.mpr (hg.trans_le hg'))
    (one_div_le_one_div_of_le hg hg')
  rw [(cost_log_product hs hp).2] at hle
  refine hle.trans ?_
  unfold s
  rw [U2.coreZeros,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,
    Multiset.sum_replicate,nsmul_eq_mul,Multiset.map_map,← Finset.sum_eq_multiset_sum,
    sum_range_succ']
  simp only [Function.comp_apply, Nat.cast_zero, Nat.cast_succ, zero_mul, sub_zero]
  unfold Z L at hc ht
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N),ht]

theorem exact_cost (hi : ∀ R : ℝ, 0 ≤ R → (∫ x in (0:ℝ)..R,
    log (1 + exp (-x))) ≤ π^2/12) {N : ℕ} (hN : 1 ≤ N) {h D b : ℝ}
    (hh : 0 < h) (hb : 1 ≤ b) :
    let k := U2.tailLength N b D h
    let s := U2.coreZeros N k h
    let L := log (max b (2*(N:ℝ))/(2*N))
    log (1 / gap (qPoly s b)) ≤ (1/h)*(L+h/2)^2 +
      2*((N:ℝ)-1)*log (1 + max b (2*(N:ℝ))/(2*N)) + π^2/(3*h) := by
  let k := U2.tailLength N b D h
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have ht : 1 ≤ max b (2*(N:ℝ))/(2*N) :=
    (one_le_div (by positivity)).mpr (le_max_right _ _)
  have he : logWeight (log (max b (2*(N:ℝ))/(2*N))) =
      log (1 + max b (2*(N:ℝ))/(2*N)) := by
    rw [logWeight,exp_log (zero_lt_one.trans_le ht)]
  refine (logWeight_product (k:=k) hN hh hb).trans ?_
  rw [he]
  linarith only [logWeight_sum hi (log_nonneg ht) hh k]

end PriceOfLocality.U3
