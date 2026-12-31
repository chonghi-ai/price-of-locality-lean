import PriceOfLocality.LSquare
import PriceOfLocality.LRootMass

/-! R4-L. The same double root is far at equality and near at a larger radius. -/
noncomputable section
namespace PriceOfLocality.Lower
open Polynomial Set

def doubleRoot : ℝ[X] := C (4/9) * (X - C (1/2))^2

theorem doubleRoot_eval (t : ℝ) : doubleRoot.eval t = (1 - 2*t)^2/9 := by
  rw [doubleRoot, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C]
  ring

theorem doubleRoot_witness :
    doubleRoot.natDegree = 2 ∧
    (∀ t ∈ band, 0 ≤ doubleRoot.eval t ∧ doubleRoot.eval t ≤ 1) ∧
    0 < doubleRoot.eval 0 ∧
    ∀ t ∈ Icc (1/2:ℝ) 1,
      0 < doubleRoot.eval (-t) ∧ doubleRoot.eval t ≤ 1/9 * doubleRoot.eval (-t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [doubleRoot, natDegree_C_mul (by norm_num : (4/9 : ℝ) ≠ 0),
        natDegree_pow, natDegree_X_sub_C, mul_one]
  · intro t ht
    obtain ⟨hl, hu⟩ := ht
    rw [doubleRoot_eval]
    constructor
    · positivity
    · nlinarith [mul_nonneg (show 0 ≤ t+1 by linarith) (show 0 ≤ 2-t by linarith)]
  · norm_num [doubleRoot_eval]
  · rintro t ⟨hl, hu⟩
    rw [doubleRoot_eval, doubleRoot_eval]
    constructor
    · exact div_pos (sq_pos_of_pos (by linarith)) (by norm_num)
    · nlinarith [mul_nonneg (show 0 ≤ t-1/4 by linarith) (sub_nonneg.mpr hu)]

theorem doubleRoot_roots :
    rootsC doubleRoot = {(1/2:ℂ), (1/2:ℂ)} := by
  rw [rootsC, doubleRoot, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  norm_num [roots_C_mul, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.replicate_succ]

theorem doubleRoot_boundary :
    near (rootsC doubleRoot) (1/2) = 0 ∧ far (rootsC doubleRoot) (1/2) = rootsC doubleRoot ∧
    count (rootsC doubleRoot) (1/2) = 0 ∧ count (rootsC doubleRoot) 1 = 2 ∧
    mass (rootsC doubleRoot) 1 = 2 * Real.log 2 := by
  have hn : near (rootsC doubleRoot) (1/2) = 0 := by
    rw [doubleRoot_roots]
    norm_num [near, Multiset.filter_cons, Multiset.filter_singleton]
  have hf := near_add_far (rootsC doubleRoot) (1/2)
  rw [hn, zero_add] at hf
  refine ⟨hn, hf, ?_, ?_⟩
  · rw [count, hn, Multiset.card_zero]
  · rw [doubleRoot_roots]
    norm_num [mass, count, near, Multiset.filter_cons, Multiset.filter_singleton, two_mul,
      Real.log_div]

end PriceOfLocality.Lower
