import PriceOfLocality.U3Shape

/-! The positive-coefficient argument in (6.16), implemented by simultaneous
monotonicity of the sum and difference of the squared products on [0,∞). -/
noncomputable section
namespace PriceOfLocality.U3

open Polynomial Set

theorem gamma_cons (s : Multiset ℝ) (z x : ℝ) :
    gamma (z ::ₘ s) x = (z^2+x^2) * gamma s x + (2*z*x) * imbalance s x := by
  simp only [gamma, imbalance, plusPoly_eval, minusPoly_eval, Multiset.map_cons,
    Multiset.prod_cons]
  ring

theorem imbalance_cons (s : Multiset ℝ) (z x : ℝ) :
    imbalance (z ::ₘ s) x = (z^2+x^2) * imbalance s x + (2*z*x) * gamma s x := by
  simp only [gamma, imbalance, plusPoly_eval, minusPoly_eval, Multiset.map_cons,
    Multiset.prod_cons]
  ring

variable {s : Multiset ℝ} (hs : ∀ z ∈ s, 0 < z)
include hs

theorem products_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gamma s x ≤ gamma s y ∧ 0 ≤ imbalance s x ∧ imbalance s x ≤ imbalance s y := by
  induction s using Multiset.induction_on with
  | empty => simp [gamma, imbalance, plusPoly_eval, minusPoly_eval]
  | cons z s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    obtain ⟨hG, hd, hD⟩ := ih hs.2
    have hz := hs.1
    have hy := hx.trans hxy
    have ha : z^2+x^2 ≤ z^2+y^2 := add_le_add_right (pow_le_pow_left₀ hx hxy 2) _
    have hb : 2*z*x ≤ 2*z*y := mul_le_mul_of_nonneg_left hxy (by positivity)
    have hg := gamma_nonneg s x
    rw [gamma_cons, gamma_cons, imbalance_cons, imbalance_cons]
    refine ⟨add_le_add (mul_le_mul ha hG hg (by positivity))
      (mul_le_mul hb hD hd (by positivity)), ?_, add_le_add (mul_le_mul ha hD hd (by positivity))
      (mul_le_mul hb hG hg (by positivity))⟩
    exact add_nonneg (mul_nonneg (by positivity) hd) (mul_nonneg (by positivity) hg)

theorem gamma_bounds {b x : ℝ} (hx : |x| ≤ b) : gamma s 0 ≤ gamma s x ∧ gamma s x ≤ gamma s b := by
  have he : gamma s |x| = gamma s x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, gamma_even]
  exact ⟨(products_mono hs le_rfl (abs_nonneg x)).1.trans he.le,
    he.ge.trans (products_mono hs (abs_nonneg x) hx).1⟩

theorem gamma_extrema {b : ℝ} (hb : 0 ≤ b) :
    IsLeast (gamma s '' Icc (-b) b) (gamma s 0) ∧
    IsGreatest (gamma s '' Icc (-b) b) (gamma s b) := by
  refine ⟨⟨⟨0, ⟨neg_nonpos.mpr hb, hb⟩, rfl⟩, ?_⟩,
    ⟨⟨b, ⟨neg_le_self hb, le_rfl⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (gamma_bounds hs (abs_le.mpr hx)).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (gamma_bounds hs (abs_le.mpr hx)).2

theorem qPoly_extrema {b : ℝ} (hb : 0 ≤ b) :
    bandMin (qPoly s b) = gamma s 0 / gamma s b ∧ bandMax (qPoly s b) = 1 := by
  have h : ∀ t ∈ band, gamma s 0 / gamma s b ≤ (qPoly s b).eval t ∧ (qPoly s b).eval t ≤ 1 := by
    intro t ht
    have hbt : |b*t| ≤ b := by
      rw [abs_mul, abs_of_nonneg hb]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hb).trans (mul_one b).le
    obtain ⟨hl, hu⟩ := gamma_bounds hs hbt
    rw [qPoly_eval]
    exact ⟨div_le_div_of_nonneg_right hl (gamma_nonneg _ _), (div_le_one (gamma_pos hs b)).mpr hu⟩
  constructor
  · have hl : IsLeast (bandValues (qPoly s b)) (gamma s 0 / gamma s b) := by
      refine ⟨⟨0, zero_mem_band, by simp only [qPoly_eval, mul_zero]⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (h t ht).1
    exact hl.csInf_eq
  · have hu : IsGreatest (bandValues (qPoly s b)) 1 := by
      refine ⟨⟨1, by norm_num [band], by simp only [qPoly_eval, mul_one, div_self (gamma_pos hs b).ne']⟩,
        ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact (h t ht).2
    exact hu.csSup_eq

end PriceOfLocality.U3
