import PriceOfLocality.U2Error
import PriceOfLocality.U2Finite

/-! Finite real-zero core. The inputs N,h,D,b are supplied before
choosing k. No infinite-grid or tail bound is required. -/
noncomputable section
namespace PriceOfLocality.U2
open Real

/-- Equations (6.8), (6.9), (6.15) and application of Lemma 6.3. -/
theorem finite_core {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) (b D : ℝ) :
    let k := tailLength N b D h
    let Z := coreZ N k h
    let s := coreZeros N k h
    IsLeast {j : ℕ | threshold N b D ≤ ((j:ℝ)+1)*h} k ∧
    0 < Z ∧ 2*(N:ℝ) ≤ Z ∧ s.card = N+k ∧ (∀ z ∈ s, Z ≤ z) ∧ recipSum s = 1/2 ∧
    cubicSum s ≤ 1/(2*Z^2) ∧ ∀ x : ℝ, 0 ≤ x → x < Z →
      0 ≤ ell s x - 2*x ∧ ell s x - 2*x ≤ (4/3)*(x^3*cubicSum s)/(1-x^2/Z^2) ∧
      |occupation (ell s x) - occupation (2*x)| ≤ max (3*exp (-3)/Z^2) (exp (-Z)) := by
  let k := tailLength N b D h
  have hp := coreZ_positive hN k hh
  have hs := coreZeros_lower hN k hh
  have hn := coreZeros_recip hN k hh
  exact ⟨tailLength_least N b D hh, hp, coreZ_lower N k hh, coreZeros_card N k h, hs, hn,
    normalized_core hp hs hn⟩

/-- The zero-tail branch realizes the singleton {2} and a nontrivial
ratio at x = 1. -/
theorem singleton_core :
    tailLength 1 1 1 1 = 0 ∧ coreZeros 1 0 1 = {2} ∧
    recipSum {2} = 1/2 ∧ cubicSum {2} = 1/8 ∧ edgeProduct {2} 1 = 1/9 := by
  have ht : threshold 1 1 1 = 1 := by norm_num [threshold]
  have hk := (tailLength_zero 1 1 1 (by norm_num : (0:ℝ) < 1)).mpr ht.le
  have hs := (coreZeros_zero 1 (by norm_num : (0:ℝ) < 1)).2
  norm_num at hs
  exact ⟨hk,hs,by norm_num [recipSum],by norm_num [cubicSum],by norm_num [edgeProduct]⟩

/-- A nonempty tail and a repeated root can occur simultaneously. -/
theorem repeated_core :
    tailLength 2 1 2 1 = 1 ∧
    coreZeros 2 1 1 =
      {coreZ 2 1 1, coreZ 2 1 1, coreZ 2 1 1 * exp 1} ∧
    recipSum (coreZeros 2 1 1) = 1/2 := by
  have ht : threshold 2 1 2 = 2 := by norm_num [threshold]
  have hh : (0:ℝ) < 1 := by norm_num
  have hu : tailLength 2 1 2 1 ≤ 1 := (tailLength_le hh).mpr (by rw [ht]; norm_num)
  have hn : tailLength 2 1 2 1 ≠ 0 := by
    intro hk
    have hle := (tailLength_zero 2 1 2 hh).mp hk
    linarith only [hle,ht]
  refine ⟨le_antisymm hu (Nat.one_le_iff_ne_zero.mpr hn),?_,
    coreZeros_recip (by decide : 1 ≤ 2) 1 hh⟩
  norm_num [coreZeros,Multiset.replicate_succ]

end PriceOfLocality.U2
