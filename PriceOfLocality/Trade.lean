import PriceOfLocality.Batch04

/-! The substitution in Corollary 6.7, at the level of individual pairs.
The hypotheses on p and v are supplied by the change of scale in Lemma 6.6. -/
noncomputable section
namespace PriceOfLocality
open Set Polynomial

def tradeFactor (J : ℕ) (β v : ℝ) : ℝ :=
  β / ((Real.pi * β / (2 * (J : ℝ))) * v)

def tradeSubst (J : ℕ) (β v : ℝ) (p : Polynomial ℝ) : Polynomial ℝ :=
  C (tradeFactor J β v) * p

variable {m J : ℕ} {δ β v : ℝ} {p q o : Polynomial ℝ}

theorem tradeFactor_spec (hJ : Odd J) (hb : 0 < β) (hv : 2 * (J : ℝ) / Real.pi ≤ v) :
    tradeFactor J β v ∈ Ioc (0 : ℝ) 1 ∧
    (Real.pi * β / (2 * (J : ℝ))) * tradeFactor J β v = β / v := by
  have hj : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ.pos
  have hπ := Real.pi_pos
  have hj' : 0 < 2 * (J : ℝ) := mul_pos two_pos hj
  have hbase := div_pos (mul_pos hπ hb) hj'
  have hv' := (div_pos hj' hπ).trans_le hv
  have he : (Real.pi * β / (2 * (J : ℝ))) * (2 * (J : ℝ) / Real.pi) = β := by
    field_simp
  unfold tradeFactor
  refine ⟨⟨div_pos hb (mul_pos hbase hv'), (div_le_one (mul_pos hbase hv')).2 ?_⟩, ?_⟩
  · exact he.ge.trans (mul_le_mul_of_nonneg_left hv hbase.le)
  · field_simp

/-- The actual polynomial argument from v7, z p(t), preserving the degree budget. -/
theorem trade_pair_explicit (hJ : Odd J) (hb : 0 < β)
    (hd : p.natDegree = 2 * J - 1)
    (ho : ∀ t : ℝ, p.eval (-t) = -p.eval t)
    (hi : ∀ t ∈ band, p.eval t ∈ band)
    (hv : 2 * (J : ℝ) / Real.pi ≤ v)
    (he : ∀ t ∈ band, |target β t - target (β / v) (p.eval t)| ≤ (J : ℝ)^2 / β^2)
    (hf : PolFeasible m δ (Real.pi * β / (2 * (J : ℝ))) q o) :
    PolFeasible ((2 * J - 1) * m) (δ + (J : ℝ)^2 / β^2) β
      (q.comp (tradeSubst J β v p)) (o.comp (tradeSubst J β v p)) ∧
    gap q ≤ gap (q.comp (tradeSubst J β v p)) := by
  obtain ⟨⟨hz,hz'⟩,hzv⟩ := tradeFactor_spec hJ hb hv
  let s := tradeSubst J β v p
  have hs (t : ℝ) : s.eval t = tradeFactor J β v * p.eval t := by
    rw [show s = C (tradeFactor J β v) * p from rfl, eval_mul, eval_C]
  have hodd (t : ℝ) : s.eval (-t) = -s.eval t := by
    rw [hs, hs, ho, mul_neg]
  have hI : ∀ t ∈ band, s.eval t ∈ band := by
    intro t ht
    rw [hs]
    apply abs_le.mp
    rw [abs_mul, abs_of_pos hz]
    exact (mul_le_of_le_one_right hz.le (abs_le.mpr (hi t ht))).trans hz'
  have hD : m * s.natDegree ≤ (2 * J - 1) * m := by
    rw [Nat.mul_comm (2 * J - 1) m]
    exact Nat.mul_le_mul_left m ((natDegree_C_mul_le _ _).trans hd.le)
  obtain ⟨hshape, hpos, hg⟩ := hf.comp_odd hodd hI
  have hnew : PolFeasible (m * s.natDegree) (δ + (J : ℝ)^2 / β^2) β
      (q.comp s) (o.comp s) := by
    refine ⟨hshape, hpos, ?_⟩
    intro t ht
    have htarget : target (Real.pi * β / (2 * (J : ℝ))) (s.eval t) =
        target (β / v) (p.eval t) := by
      rw [target, target, hs, ← mul_assoc, hzv]
    rw [eval_comp, eval_comp]
    apply (abs_sub_le _ (target (Real.pi * β / (2 * (J : ℝ))) (s.eval t)) _).trans
    refine add_le_add (hf.accuracy _ (hI t ht)) ?_
    rw [htarget, abs_sub_comm]
    exact he t ht
  exact ⟨hnew.weaken hD le_rfl, hg⟩

theorem trade_pair (hJ : Odd J) (hb : 0 < β)
    (hd : p.natDegree = 2 * J - 1)
    (ho : ∀ t : ℝ, p.eval (-t) = -p.eval t)
    (hi : ∀ t ∈ band, p.eval t ∈ band)
    (hv : 2 * (J : ℝ) / Real.pi ≤ v)
    (he : ∀ t ∈ band, |target β t - target (β / v) (p.eval t)| ≤ (J : ℝ)^2 / β^2)
    (hf : PolFeasible m δ (Real.pi * β / (2 * (J : ℝ))) q o) :
    ∃ q' o', PolFeasible ((2 * J - 1) * m) (δ + (J : ℝ)^2 / β^2) β q' o' ∧
      gap q ≤ gap q' :=
  ⟨_, _, trade_pair_explicit hJ hb hd ho hi hv he hf⟩

end PriceOfLocality
