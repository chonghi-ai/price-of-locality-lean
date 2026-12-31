import PriceOfLocality.V6Threshold

/-! Two half-endpoint weights describe every affine polynomial. The
relation at the three nodes forces the signed combination of φ and ψ. -/
noncomputable section
namespace PriceOfLocality.Five
open Real Polynomial

def ramp (p q t : ℝ) : ℝ := p*(1-t)+q*(1+t)

theorem ramp_ends (p q : ℝ) : ramp p q (-1) = 2*p ∧ ramp p q 1 = 2*q := by
  unfold ramp
  constructor <;> ring

theorem ramp_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) {t : ℝ} (ht : t ∈ band) :
    0 ≤ ramp p q t :=
  add_nonneg (mul_nonneg hp (sub_nonneg.mpr ht.2))
    (mul_nonneg hq (by linarith [ht.1]))

theorem ramp_positive {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {t : ℝ} (ht : t ∈ band) :
    0 < ramp p q t := by
  unfold ramp
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr hlt))
      (mul_nonneg hq.le (by linarith [ht.1]))
  · simpa using hq

theorem polynomial_ramp {p : ℝ[X]} (hd : p.natDegree ≤ 1)
    (h : ∀ x ∈ band, 0 ≤ p.eval x) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ ∀ x, p.eval x = ramp u v x := by
  refine ⟨p.eval (-1)/2, p.eval 1/2,
    div_nonneg (h _ (by norm_num [band])) (by norm_num),
    div_nonneg (h _ (by norm_num [band])) (by norm_num), fun x => ?_⟩
  simp only [eval_eq_sum_range' (show p.natDegree < 2 by omega),
    Finset.sum_range_succ, Finset.sum_range_zero,ramp]
  ring

theorem dd_ramp (p q : ℝ) : dd (ramp p q) = 0 := by
  unfold dd ramp
  apply div_eq_zero_iff.mpr
  left
  ring

theorem dd_times_ramp (β p q : ℝ) :
    dd (fun t => g β t * ramp p q t) = p*psi β + q*phi β := by
  unfold psi phi dd ramp
  ring

theorem dd_interpolation {F : ℝ → ℝ} (hd : dd F = 0) {u v : ℝ}
    (hm : F tm = ramp u v tm) (h1 : F 1 = ramp u v 1) :
    ∀ t, Node t → F t = ramp u v t := by
  rintro _ (rfl|rfl|rfl)
  · exact hm
  · have hh := dd_ramp u v
    unfold dd at hh hd
    rw [hm,h1] at hd
    have h := (div_left_inj' den_pos.ne').mp (hd.trans hh.symm)
    exact mul_left_cancel₀ (sub_pos.mpr tm_upper).ne' (by linarith only [h])
  · exact h1

theorem affine_necessary {β p q : ℝ} (hb : 0 < β) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hne : ¬(p=0 ∧ q=0)) {u v : ℝ}
    (h : ∀ t, Node t → g β t * ramp p q t = ramp u v t) : phi β ≤ 0 := by
  have hd : p*psi β + q*phi β = 0 := by
    rw [← dd_times_ramp,← dd_ramp u v]
    unfold dd
    dsimp only
    rw [h tm (Or.inl rfl),h tp (Or.inr (Or.inl rfl)),h 1 (Or.inr (Or.inr rfl))]
  by_contra! hφ
  have hz := (add_eq_zero_iff_of_nonneg (mul_nonneg hp (psi_pos hb).le)
    (mul_nonneg hq hφ.le)).mp hd
  exact hne ⟨(mul_eq_zero.mp hz.1).resolve_right (psi_pos hb).ne',
    (mul_eq_zero.mp hz.2).resolve_right hφ.ne'⟩

end PriceOfLocality.Five
