import PriceOfLocality.LRootBase
import PriceOfLocality.LSeparation

/-! Positive real zeros suffice for the external (5.10). -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Set

theorem realRatio_nonneg (s : Multiset ℝ) (t : ℝ) : 0 ≤ realRatio s t := by
  induction s using Multiset.induction_on with
  | empty => simp [realRatio]
  | cons x s ih =>
    simp only [realRatio, Multiset.map_cons, Multiset.prod_cons] at *
    exact mul_nonneg (sq_nonneg _) ih

theorem realRootReplacement {s : Multiset ℂ} {t : ℝ} (ht : 0 < t)
    (hs : ∀ z ∈ s, z ≠ 0) (hd : factors s (-(t:ℂ)) ≠ 0) :
    realRatio (s.map norm) t ≤ (‖factors s t‖/‖factors s (-(t:ℂ))‖)^2 := by
  induction s using Multiset.induction_on with
  | empty => simp [realRatio, factors]
  | cons w s ih =>
    simp only [Multiset.forall_mem_cons] at hs
    have hw := hs.1
    have hf (x : ℂ) : factors (w ::ₘ s) x = (1-x/w)*factors s x := by simp [factors]
    rw [hf] at hd
    obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hd
    have e1 : 1-(t:ℂ)/w = (w-t)/w := by field_simp
    have e2 : 1-(-(t:ℂ))/w = (w+t)/w := by field_simp; ring
    rw [e2] at hp
    have hwp : 0 < ‖w+(t:ℂ)‖ := norm_pos_iff.mpr (div_ne_zero_iff.mp hp).1
    have hi : |(‖w‖-t)/(‖w‖+t)| ≤ ‖1-(t:ℂ)/w‖/‖1-(-(t:ℂ))/w‖ := by
      rw [e1,e2,norm_div,norm_div,div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hw),
        abs_div,abs_of_pos (show 0 < ‖w‖ + t by positivity)]
      have hnt : ‖(t:ℂ)‖ = t := by simp [abs_of_pos ht]
      exact div_le_div₀ (norm_nonneg _) (by simpa only [hnt] using abs_norm_sub_norm_le w (t:ℂ))
        hwp (by simpa only [hnt] using norm_add_le w (t:ℂ))
    rw [Multiset.map_cons, hf, hf, norm_mul, norm_mul, mul_div_mul_comm, mul_pow]
    simp only [realRatio, Multiset.map_cons, Multiset.prod_cons]
    change ((‖w‖-t)/(‖w‖+t))^2*realRatio (s.map norm) t ≤ _
    apply mul_le_mul _ (ih hs.2 hq) (realRatio_nonneg _ _) (sq_nonneg _)
    exact sq_le_sq.mpr (hi.trans (le_abs_self _))

theorem mu_pos {μ : ℝ → ℝ} (hμ : muLog μ) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    0 < μ v :=
  lt_of_lt_of_le (Real.log_pos ((lt_div_iff₀ hv).mpr (by simpa))) (hμ v hv hv1)

theorem count_separation {μ : ℝ → ℝ} (hμ : muLog μ) (hz : separation μ)
    {s : Multiset ℂ} {a b v : ℝ} (hs : ∀ z ∈ s, z ≠ 0)
    (ha : 0 < a) (hab : a < b) (hv : 0 < v) (hv1 : v < 1)
    (hp : ∀ t ∈ Icc a b, factors s (-(t:ℂ)) ≠ 0 ∧
       (‖factors s t‖/‖factors s (-(t:ℂ))‖)^2 ≤ v) :
    μ v / π^2 * log (b / a) ≤ (s.card : ℝ) := by
  have hprod : ∀ t ∈ Icc a b, realRatio (s.map norm) t ≤ v :=
    fun t ht => (realRootReplacement (ha.trans_le ht.1) hs (hp t ht).1).trans (hp t ht).2
  have hcard : 1 ≤ (s.map norm).card := by
    by_contra! h
    have he := Multiset.card_eq_zero.mp (by omega : (s.map norm).card = 0)
    have ht := hprod a (left_mem_Icc.mpr hab.le)
    simp only [he, realRatio, Multiset.map_zero, Multiset.prod_zero] at ht
    exact hv1.not_ge ht
  have hs' : ∀ x ∈ s.map norm, 0 < x := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
    exact norm_pos_iff.mpr (hs w hw)
  have hb := ha.trans hab
  have hsep := hz _ a b v hs' hcard ha hab hv hv1 hprod
  rw [Multiset.card_map] at hsep
  have hl := hμ (a/b) (by positivity) ((div_lt_one hb).mpr hab)
  rw [one_div, inv_div] at hl
  calc
    _ ≤ μ v / π^2 * μ (a/b) :=
      mul_le_mul_of_nonneg_left hl (div_nonneg (mu_pos hμ hv hv1).le (sq_nonneg _))
    _ = _ := div_mul_eq_mul_div _ _ _
    _ ≤ _ := hsep

end PriceOfLocality.Lower
