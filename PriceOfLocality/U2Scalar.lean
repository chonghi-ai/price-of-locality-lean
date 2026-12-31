import PriceOfLocality.Batch04
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! Scalar bounds for Lemma 6.3. The logarithmic remainder below is
four times artanh(t) - t, with the factor four applying to both terms. -/
noncomputable section
namespace PriceOfLocality.U2
open Set Real

def edgeRemainder (t : ℝ) : ℝ := 2 * (log (1+t) - log (1-t)) - 4*t

theorem edgeDerivative {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt edgeRemainder (4*t^2/(1-t^2)) t := by
  have hp : 0 < 1 + t := by linarith
  have hn : 0 < 1 - t := by linarith
  have hd : 0 < 1 - t^2 := by nlinarith
  have h := hasDerivAt_id' t
  have p := (h.const_add 1).log hp.ne'
  have n := (h.const_sub 1).log hn.ne'
  have e : 4*t^2/(1-t^2) = 2*(1/(1+t)- -1/(1-t)) - 4*1 := by
    field_simp
    ring
  rw [e]
  exact ((p.sub n).const_mul 2).sub (h.const_mul 4)

theorem end_le_of_slope {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ}
    (h : ∀ t ∈ Icc 0 a, ∃ d, HasDerivAt f d t ∧ 0 ≤ d) : f 0 ≤ f a := by
  have hm : MonotoneOn f (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (h t ht).choose_spec.1.continuousAt.continuousWithinAt
    · intro t ht
      exact (h t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d,hd,hn⟩ := h t (interior_subset ht)
      exact hd.deriv.symm ▸ hn
  exact hm ⟨le_rfl,ha⟩ ⟨ha,le_rfl⟩ ha

/-- Compare derivatives with 4t² / (1-ρ²) on [0,u]. -/
theorem edgeRemainder_bounds {u ρ : ℝ} (hu : 0 ≤ u) (hur : u ≤ ρ) (hr : ρ < 1) :
    0 ≤ edgeRemainder u ∧ edgeRemainder u ≤ (4/3)/(1-ρ^2) * u^3 := by
  have hr0 := hu.trans hur
  have hd : 0 < 1-ρ^2 := by nlinarith
  have hz : edgeRemainder 0 = 0 := by simp [edgeRemainder]
  have h1 : edgeRemainder 0 ≤ edgeRemainder u := by
    apply end_le_of_slope hu
    intro t ht
    have ht' := (ht.2.trans hur).trans_lt hr
    have hden : 0 < 1-t^2 := by nlinarith [ht.1]
    exact ⟨_,edgeDerivative ht.1 ht',div_nonneg (by positivity) hden.le⟩
  let c : ℝ := (4/3)/(1-ρ^2)
  have h2 : c*0^3 - edgeRemainder 0 ≤ c*u^3 - edgeRemainder u := by
    apply end_le_of_slope (f := fun t => c*t^3 - edgeRemainder t) hu
    intro t ht
    have ht' := (ht.2.trans hur).trans_lt hr
    refine ⟨_, ((((hasDerivAt_id' t).pow 3).const_mul c).sub (edgeDerivative ht.1 ht')), ?_⟩
    apply sub_nonneg.mpr
    calc
      4*t^2 / (1-t^2) ≤ 4*t^2 / (1-ρ^2) :=
        div_le_div_of_nonneg_left (by positivity) hd
          (sub_le_sub_left (pow_le_pow_left₀ ht.1 (ht.2.trans hur) 2) _)
      _ = _ := by dsimp [c]; ring
  rw [hz] at h1 h2
  exact ⟨h1, by change edgeRemainder u ≤ c*u^3; linarith⟩

/-- Single-root logarithm, evaluated only at positive ratios. -/
theorem edge_single {Z x z : ℝ} (hx : 0 ≤ x) (hxZ : x < Z) (hz : Z ≤ z) :
    0 ≤ -log (((z-x)/(z+x))^2) - 4*x*z⁻¹ ∧
    -log (((z-x)/(z+x))^2) - 4*x*z⁻¹ ≤
      ((4/3)*x^3/(1-x^2/Z^2)) * (z⁻¹)^3 := by
  have hZ := hx.trans_lt hxZ
  have hp := hZ.trans_le hz
  have hu := div_nonneg hx hp.le
  have hur := div_le_div_of_nonneg_left hx hZ hz
  have hr := (div_lt_one hZ).mpr hxZ
  have hm := hur.trans_lt hr
  have hrw : (z-x)/(z+x) = (1-x/z)/(1+x/z) := by
    have h1 : 0 < 1+x/z := by linarith
    have h2 : 0 < z+x := by linarith
    field_simp
  have he : -log (((z-x)/(z+x))^2) - 4*x*z⁻¹ = edgeRemainder (x/z) := by
    rw [hrw, log_pow, log_div (by linarith) (by linarith),edgeRemainder, div_eq_mul_inv]
    push_cast
    ring
  rw [he]
  obtain ⟨h₁,h₂⟩ := edgeRemainder_bounds hu hur hr
  refine ⟨h₁, h₂.trans_eq ?_⟩
  rw [div_pow, div_eq_mul_inv x z]
  ring

end PriceOfLocality.U2
