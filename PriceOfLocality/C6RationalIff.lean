import PriceOfLocality.C6Factor
import PriceOfLocality.C6Station

/-! Corollary 3.5. The positive-rate realization is stationary on all
local even observables, not only on the covariance tests. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real Polynomial Filter

def hasStationaryAction (n : ℝ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : Fam) (J : ι → Fam), H ∈ localAlg ∧
    EvenObs H ∧ Same (star H) H ∧ (∀ i, J i ∈ localAlg) ∧
    (∃ i, ¬ Scalar (J i)) ∧ stationary₂ n H J

variable {n : ℝ → ℝ}

theorem rational_unit_circle :
    RationalOnCircle n ↔ ∃ A B : ℂ[X],
      (∀ z : ℂ, ‖z‖ = 1 → B.eval z ≠ 0) ∧
      ∀ x : ℝ, (n x:ℂ) = A.eval (wave x) / B.eval (wave x) := by
  constructor
  · rintro ⟨A,B,h⟩
    refine ⟨A,B,?_,fun x => (eq_div_iff (h x).1).mpr (h x).2.symm⟩
    intro z hz
    obtain ⟨t,rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
    exact (h t).1
  · rintro ⟨A,B,hb,h⟩
    have he (x : ℝ) : B.eval (wave x) ≠ 0 := hb _ (Complex.norm_exp_ofReal_mul_I x)
    exact ⟨A,B,fun x => ⟨he x,((eq_div_iff (he x)).mp (h x)).symm⟩⟩

theorem necessary (hn : interior n) (hs : hasStationaryAction n) : RationalOnCircle n := by
  obtain ⟨ι,hi,H,J,hh,_,_,hj,⟨i,hu⟩,hs⟩ := hs
  have ha : ∀ᶠ m : ℕ in atTop, ∀ i, tau (m:ℤ) (J i) ∈ locAlg (win (2*m)) :=
    eventually_all.mpr fun i => eventually_win (hj i)
  obtain ⟨m,hm⟩ := ha.exists
  obtain ⟨hg,hl,_⟩ := total_rates hn.symb hm
  exact rational_from_balance hn.2.1 hg hl
    (fun hz => hu (scalar_from_shift (zero_total_scalar hn hm hz i)))
    (chain_balance hn hh hm (hs.shift m))

theorem linear_realization (hn : interior n) (hr : RationalOnCircle n) :
    ∃ (m : ℕ) (u v : Fin (m+1) → ℂ),
      (∀ b, linearPair u v b ∈ locAlg (win m) ∧ twist (linearPair u v b) =
        -linearPair u v b ∧ ¬ Scalar (linearPair u v b)) ∧
      (∀ x, 0 < linRate u x ∧ 0 < linRate v x ∧ 0 < linRate u x + linRate v x ∧
        n x * (linRate u x + linRate v x) = linRate v x) ∧
      stationaryEven n 0 (linearPair u v) := by
  obtain ⟨m,g,l,hg,hl,h⟩ := positive_rates hn hr
  obtain ⟨u,v,_,_,hu,hv,he⟩ := factor_rates hg hl h
  have hp (x : ℝ) := add_pos (hu x) (hv x)
  exact ⟨m,u,v,fun b => ⟨pair_local _ _ b,pair_odd _ _ b,pair_nonscalar hu hv b⟩,
    fun x => ⟨hu x,hv x,hp x,he x⟩,pair_stationary hn hp he⟩

theorem sufficient (hn : interior n) (hr : RationalOnCircle n) : hasStationaryAction n := by
  obtain ⟨m,u,v,h,_,he⟩ := linear_realization hn hr
  obtain ⟨ha,hb,hc⟩ := zero_density_legal
  exact ⟨Bool,inferInstance,0,linearPair u v,ha,hb,hc,
    fun b => loc_le _ (h b).1,⟨false,(h false).2.2⟩,he.twoPoint⟩

theorem rational_characterization (hn : interior n) :
    hasStationaryAction n ↔ RationalOnCircle n := ⟨necessary hn,sufficient hn⟩

end PriceOfLocality.Chain
