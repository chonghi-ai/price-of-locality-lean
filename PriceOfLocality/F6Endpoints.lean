import PriceOfLocality.F6Pair
import PriceOfLocality.F6Center
import Mathlib.Analysis.Matrix.Order

/-! Zero gain gives a positive, trace-one, nonfaithful density.
The normalized stationary solution is still unique and the odd mode
decays at half the even gap. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
open scoped ComplexOrder
variable {N : ℕ}

theorem empty_mode {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    (i : Fin N) (hz : n i = 0) :
    (density n).PosSemidef ∧ (density n).trace = 1 ∧ ¬ (density n).PosDef ∧
    ann i ≠ 0 ∧ ev (density n) (star (ann i) * ann i) = 0 := by
  have h : weight n (fun _ => true) = 0 := by
    rw [weight,prod_eq_zero (mem_univ i)]
    simp [hz]
  refine ⟨Matrix.PosSemidef.diagonal (fun b => Complex.nonneg_iff.mpr ⟨weight_nonneg hn b,rfl⟩),
    trace_density _,?_,?_,by rw [occupation,hz,Complex.ofReal_zero]⟩
  · intro hp
    have ha := hp.diag_pos (i := fun _ => true)
    simp [density,h] at ha
  · intro he
    have ha := ann_star_anti i i
    simp [he] at ha

theorem zero_side_jumps (v u : Fin 1 → ℂ) (hv : v = 0) (hu : u = 1) :
    ∀ t, linRate v t = 0 ∧ linRate u t = 1 := by
  intro t
  simp [hv,hu,linRate,ampl,wave]

theorem vacuum_example :
    let e := fun _ : Fin 1 => (2:ℝ)
    let l := fun _ : Fin 1 => (1:ℝ)
    let g := fun _ : Fin 1 => (0:ℝ)
    let ρ := density (occRate l g)
    let J := singleJumps (N := 1) (m := 0) 0 1
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ¬ ρ.PosDef ∧
    total (modeH e) J ρ = 0 ∧
    (∀ σ : Op 1, σ.trace = 1 → total (modeH e) J σ = 0 → σ = ρ) ∧
    IsLeast (evenRates e l g) 1 ∧
    (∃ A : Op 1, A ≠ 0 ∧ par A = -A ∧
      adjModes e l g A = (-(1:ℂ)/2-Complex.I*2) • A) := by
  intro e l g ρ J
  have h : ∀ i, 0 < l i + g i := fun i => by norm_num [l,g]
  have hm : ∀ i, occRate l g i ∈ Set.Icc (0:ℝ) 1 := by
    intro i; norm_num [occRate,l,g]
  obtain ⟨hs,ht,hn,_⟩ := empty_mode hm 0 (by norm_num [occRate,l,g])
  have he (σ : Op 1) : total (modeH e) J σ = modeGen e l g σ := by
    have ha := zero_side_jumps 0 1 rfl rfl
    have hl : linRate (m := 0) 1 ∘ angle = l := funext fun i => (ha (angle i)).2
    have hg : linRate (m := 0) 0 ∘ angle = g := funext fun i => (ha (angle i)).1
    rw [show J = singleJumps (m := 0) 0 1 from rfl,single_modes,hl,hg]
  refine ⟨hs,ht,hn,by rw [he]; exact mode_stationary _ _ _ h,?_,?_,?_⟩
  · intro σ hσ h0
    exact mode_unique _ _ _ h σ hσ ((he σ).symm.trans h0)
  · simpa only [l,g,add_zero] using even_gap e l g h 0 (fun _ => le_rfl)
  · simpa only [l,g,e,Complex.ofReal_one,Complex.ofReal_zero,add_zero,Complex.ofReal_ofNat] using
      odd_eigen e l g h 0

end PriceOfLocality.RingCAR
