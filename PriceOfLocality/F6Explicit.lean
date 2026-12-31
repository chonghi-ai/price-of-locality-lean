import PriceOfLocality.F6Hopping
import PriceOfLocality.U3Shape
import PriceOfLocality.Lift

/-! The explicit square family (v7 §§6.1, 6.3), retaining the common
normalization used by qPoly and oPoly. No spectral factorization is needed. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real U3 Fin.NatCast

def scaledFactor (s : Multiset ℝ) (b : ℝ) (p : ℝ[X]) :=
  C (√(gamma s b))⁻¹ * p.comp (C (b/2)*X)

def coreWindow (s : Multiset ℝ) (b : ℝ) (p : ℝ[X]) :=
  window s.card (scaledFactor s b p)

variable {s : Multiset ℝ} {p : ℝ[X]}

theorem scaled_degree (hp : p.natDegree ≤ s.card) (b : ℝ) :
    (scaledFactor s b p).natDegree ≤ s.card := by
  have h : (C (b/2)*X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X.le
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_comp_le.trans ((Nat.mul_le_mul hp h).trans (Nat.mul_one _).le))

theorem core_rate (hp : p.natDegree ≤ s.card) (b t : ℝ) :
    linRate (coreWindow s b p) t = p.eval (b*cos t)^2 / gamma s b := by
  rw [coreWindow,window_rate (scaled_degree hp b),scaledFactor,eval_mul,eval_C,
    eval_comp,eval_mul,eval_C,eval_X,show b/2 * (2*cos t) = b*cos t by ring,
    mul_pow,inv_pow,sq_sqrt (gamma_nonneg s b),div_eq_inv_mul]

theorem core_position (hp : p.natDegree ≤ s.card) (b : ℝ)
    {N : ℕ} [NeZero N] (x : Fin N) :
    let L := lin (coreWindow s b p) (x-(s.card:Fin N))
    L = smear ((aeval hopOne (scaledFactor s b p)) (point x)) ∧
    L ∈ arcAlg (2*s.card) (x-(s.card:Fin N)) ∧
    star L ∈ arcAlg (2*s.card) (x-(s.card:Fin N)) := by
  dsimp only [coreWindow]
  rw [centered_lin (scaled_degree hp b),smear_spec]
  exact ⟨rfl,centered_local (scaled_degree hp b) x⟩

theorem explicit_rates (hs : ∀ z ∈ s, 0 < z) (b : ℝ) :
    linRate (coreWindow s b (plusPoly s)) = gainRate (qPoly s b) (oPoly s b) ∧
    linRate (coreWindow s b (minusPoly s)) = lossRate (qPoly s b) (oPoly s b) := by
  have h := gamma_pos hs b
  constructor
  · funext t
    rw [core_rate (plusPoly_degree s).le,gainRate,pump_eval,qPoly_eval,oPoly_eval]
    field_simp
    rw [gamma,imbalance]
    ring
  · funext t
    rw [core_rate (minusPoly_degree s).le,lossRate,(poly_shape hs b).pump_reflect,
      qPoly_eval,oPoly_eval]
    field_simp
    rw [gamma,imbalance]
    ring

theorem explicit_stationary (hs : ∀ z ∈ s, 0 < z) (b : ℝ)
    {N : ℕ} [NeZero N] (e : Fin N → ℝ) :
    total (modeH e) (singleJumps (coreWindow s b (plusPoly s)) (coreWindow s b (minusPoly s)))
      (density (fun i => occ s (b*cos (angle i)))) = 0 := by
  have hp (i : Fin N) :
      0 < (gainRate (qPoly s b) (oPoly s b) ∘ angle) i +
        (lossRate (qPoly s b) (oPoly s b) ∘ angle) i := by
    rw [Function.comp_apply,Function.comp_apply,(poly_shape hs b).rate_sum]
    exact qPoly_pos hs _ _
  obtain ⟨hv,hu⟩ := explicit_rates hs b
  have he : occRate (linRate (coreWindow s b (minusPoly s)) ∘ angle)
      (linRate (coreWindow s b (plusPoly s)) ∘ angle) =
      fun i : Fin N => occ s (b*cos (angle i)) := by
    funext i
    rw [occRate,Function.comp_apply,Function.comp_apply,core_rate (plusPoly_degree s).le,
      core_rate (minusPoly_degree s).le,add_comm,←add_div,
      div_div_div_cancel_right₀ (gamma_pos hs b).ne']
    rfl
  rw [single_modes,←he]
  apply mode_stationary
  rw [hu,hv]
  intro i
  rw [add_comm]
  exact hp i

end PriceOfLocality.RingCAR
