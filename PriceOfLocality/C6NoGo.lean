import PriceOfLocality.C6Balance
import PriceOfLocality.R6Exp

/-! Theorem 3.4. The proof also works without using parity or self-adjointness
of the Hamiltonian density, since its contribution on two-point tests is zero. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real Finset Filter

def thermalOcc (β : ℝ) (ε : ℝ → ℝ) (x : ℝ) := (1 + Real.exp (β*ε x))⁻¹

variable {ι : Type} [Fintype ι] {d : ℕ} {β : ℝ} {ε : ℝ → ℝ}
  {J : ι → Fam} {H : Fam}

theorem thermal_interior (he : Trig d ε) (β : ℝ) : interior (thermalOcc β ε) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp only [thermalOcc,he.periodic x]
  · apply (continuous_const.add (continuous_const.mul he.continuous).rexp).inv₀
    intro x
    change 1 + Real.exp (β*ε x) ≠ 0
    positivity
  · intro x
    unfold thermalOcc
    exact ⟨by positivity,inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (exp_pos _))⟩

theorem all_scalar (he : Trig d ε) (hne : ¬ ∃ c, ∀ x, ε x = c) (hb : 0 < β)
    (hh : H ∈ localAlg) (hj : ∀ i, J i ∈ localAlg) (hs : stationary₂ (thermalOcc β ε) H J) :
    ∀ i, Scalar (J i) := by
  have ha : ∀ᶠ m : ℕ in atTop, ∀ i, tau (m:ℤ) (J i) ∈ locAlg (win (2*m)) :=
    eventually_all.mpr fun i => eventually_win (hj i)
  obtain ⟨m,hm⟩ := ha.exists
  let A := fun i => tau (m:ℤ) (J i)
  let g := gainAll (2*m) (thermalOcc β ε) A
  let l := lossAll (2*m) (thermalOcc β ε) A
  have hn := thermal_interior he β
  obtain ⟨hg,hl,_⟩ := total_rates hn.symb hm
  have e (x : ℝ) : l x = Real.exp (β*ε x)*g x := by
    have b : (1+Real.exp (β*ε x))⁻¹ * (g x + l x) = g x :=
      chain_balance hn hh hm (hs.shift m) x
    field_simp at b
    linarith
  have hz := nonrational he hg hl hb hne e
  intro i
  exact scalar_from_shift (zero_total_scalar hn hm (fun x => by rw [(hz x).1,(hz x).2,add_zero]) i)

theorem infinite_chain_no_go (he : Trig d ε) (hne : ¬ ∃ c, ∀ x, ε x = c) (hb : 0 < β)
    (hh : H ∈ localAlg) (hj : ∀ i, J i ∈ localAlg) (hs : stationary₂ (thermalOcc β ε) H J) :
    ∀ i, Scalar (J i) ∧ (∀ s : ℤ, ∀ X : Fam, Same (D (tau s (J i)) X) 0) ∧
      ∀ X ∈ localAlg, averaged true (dataK (thermalOcc β ε)) (J i) X = 0 := by
  intro i
  have h := all_scalar he hne hb hh hj hs i
  refine ⟨h,?_,fun _ hx => averaged_scalar (symbol_available (thermal_interior he β).symb)
    (hj i) h hx⟩
  intro s X
  obtain ⟨z,hz⟩ := h
  exact scalar_D ⟨z,hz.mono fun _ e t => e (s+t)⟩ X

theorem no_even_stationarity (he : Trig d ε) (hne : ¬ ∃ c, ∀ x, ε x = c) (hb : 0 < β)
    (hh : H ∈ localAlg) (hj : ∀ i, J i ∈ localAlg) (h : ∃ i, ¬ Scalar (J i)) :
    ¬ stationaryEven (thermalOcc β ε) H J := by
  obtain ⟨i,hi⟩ := h
  exact fun hs => hi (all_scalar he hne hb hh hj hs.twoPoint i)

end PriceOfLocality.Chain
