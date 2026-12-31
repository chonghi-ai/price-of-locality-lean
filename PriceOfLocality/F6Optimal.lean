import PriceOfLocality.F6Pair
import PriceOfLocality.Batch04

/-! The full-circle physical values, with arbitrary finite families of
translated jumps per side, agree as sets before adjoining zero. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Set
variable {m : ℕ} {δ β : ℝ}

def jumpValues (m : ℕ) (δ β : ℝ) : Set ℝ :=
  {r | ∃ (a b : ℕ) (v : Fin a → Fin (m+1) → ℂ) (u : Fin b → Fin (m+1) → ℂ),
    (∀ t, 0 < sumRate v t + sumRate u t) ∧
    (∀ t, |sumRate v t / (sumRate v t + sumRate u t) - thermal β t| ≤ δ) ∧
    r = circGap (sumRate v) (sumRate u)}

theorem jumpValues_eq (m : ℕ) (δ β : ℝ) : jumpValues m δ β = circValues m δ β := by
  ext r
  constructor
  · rintro ⟨a,b,v,u,hp,ha,hr⟩
    obtain ⟨hg,hg'⟩ := sumRate_spec v
    obtain ⟨hl,hl'⟩ := sumRate_spec u
    exact ⟨_,_,⟨hg,hl,hg',hl',hp,ha⟩,hr⟩
  · rintro ⟨g,l,hf,hr⟩
    obtain ⟨v,u,hv,hu,_⟩ := single_realization hf.gain hf.loss hf.gain_nonneg hf.loss_nonneg
    have h (w : Fin (m+1) → ℂ) : sumRate (fun _ : Fin 1 => w) = linRate w := by
      funext t
      simp [sumRate]
    refine ⟨1,1,fun _ => v,fun _ => u,?_⟩
    rw [h,h,hv,hu]
    exact ⟨hf.positive,hf.accuracy,hr⟩

theorem jumpValue_eq (m : ℕ) (δ β : ℝ) :
    valueWithZero (jumpValues m δ β) = lpValue m δ β := by
  rw [jumpValues_eq,←polValue_eq_lpValue,←circValue_eq_polValue]
  rfl

theorem physical_attainment (hp : 0 < circValue m δ β) :
    ∃ (q o : Polynomial ℝ) (v u : Fin (m+1) → ℂ),
      LPFeasible m δ β q o (lpValue m δ β) ∧
      linRate v = gainRate q o ∧ linRate u = lossRate q o ∧
      CircFeasible m δ β (linRate v) (linRate u) ∧
      circMax (linRate v) (linRate u) = 1 ∧
      circGap (linRate v) (linRate u) = circValue m δ β ∧
      ∀ {N : ℕ} [NeZero N] (e : Fin N → ℝ),
        total (modeH e) (singleJumps v u)
          (density (occRate (linRate u ∘ angle) (linRate v ∘ angle))) = 0 := by
  obtain ⟨q,o,hq,_,_,_,_,hf,hm,hg⟩ := positive_attainment hp
  obtain ⟨v,u,hv,hu,_⟩ := single_realization hf.gain hf.loss hf.gain_nonneg hf.loss_nonneg
  refine ⟨q,o,v,u,hq,hv,hu,?_,?_,?_,?_⟩
  · rwa [hv,hu]
  · rwa [hv,hu]
  · rwa [hv,hu]
  · intro N _ e
    exact single_stationary v u e (by rw [hv,hu]; exact hf.positive)

end PriceOfLocality.RingCAR
