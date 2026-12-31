import PriceOfLocality.EllLog
import PriceOfLocality.LLower

/-! The remaining separation input is precisely the positive-root
specialization used in LT03. The test interval includes the zero. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set Lower

theorem separation_example :
    let H : Multiset ℝ := {2}
    (∀ z ∈ H, 0 < z) ∧ H.card = 1 ∧
    (∀ t ∈ Icc (1:ℝ) 4, 0 < 2+t ∧ realRatio H t ≤ 1/9) ∧
    realRatio H 1 = 1/9 ∧ realRatio H 2 = 0 ∧ realRatio H 4 = 1/9 := by
  dsimp only
  refine ⟨by norm_num, by simp, ?_, by norm_num [realRatio], by norm_num [realRatio],
    by norm_num [realRatio]⟩
  intro t ht
  have ht' : 0 < 2+t := by linarith [ht.1]
  refine ⟨ht',?_⟩
  simp only [realRatio, Multiset.map_singleton, Multiset.prod_singleton]
  have ha : |(2-t)/(2+t)| ≤ 1/3 := by
    rw [abs_div, abs_of_pos ht', div_le_iff₀ ht', abs_le]
    constructor <;> linarith [ht.1,ht.2]
  rw [show (1:ℝ)/9 = (1/3)^2 by norm_num]
  exact sq_le_sq.mpr (by rwa [abs_of_pos (by norm_num : (0:ℝ) < 1/3)])

/-- The concrete version of (2.9). No further analytic inputs besides
the separation inequality are required for this direction. -/
theorem lower (hsep : Lower.separation mu) {δ ε : ℝ} (hd : 0 < δ)
    (hu : δ < 1/2) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      circValue m δ β ≤ exp (-((costCoeff mu δ - ε)*(log (β/m))^2)) :=
  Lower.uniform_lower Ell.muLog hsep mu_cont hd hu he

end PriceOfLocality.Ell
