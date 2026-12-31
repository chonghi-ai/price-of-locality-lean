import PriceOfLocality.EBalance
import PriceOfLocality.EVanish
import PriceOfLocality.ZRing

/-! Finite ring obstruction with the original jumps, including mixed parity.
The Hamiltonian correction drops out even before using its Hermiticity. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N m : ℕ} [NeZero N] {ι : Type} [Fintype ι]

theorem zero_sums (hN : 4*m+2 ≤ N) {β : ℝ} (hb : 0 < β)
    {H : Op N} {x₀ : ι → Fin N} {j : ι → Op N}
    (hl : ∀ k, j k ∈ arcAlg m (x₀ k)) (hs : total H j (gibbs β (ham N)) = 0) :
    (∀ x, gainSum m (fermi β) x₀ j x = 0) ∧ (∀ x, lossSum m (fermi β) x₀ j x = 0) := by
  have hm : m < N := by omega
  have hn (i : Fin N) := Set.Ioo_subset_Icc_self (fermi_mem β i)
  have h (k : ι) := ring_rate hn hm (hl k)
  exact ring_obstruction hN hb
    (trig_finite univ _ (fun k => (h k).1))
    (trig_finite univ _ (fun k => (h k).2.1))
    (fun x => sum_nonneg fun k _ => (h k).2.2.1 x)
    (fun x => sum_nonneg fun k _ => (h k).2.2.2.1 x)
    (balance_gibbs hm hl hs)

theorem ring_scalar (hN : 4*m+2 ≤ N) {β : ℝ} (hb : 0 < β)
    {H : Op N} {x₀ : ι → Fin N} {j : ι → Op N}
    (hl : ∀ k, j k ∈ arcAlg m (x₀ k)) (hs : total H j (gibbs β (ham N)) = 0) :
    ∀ k, ∃ z : ℂ, j k = z • (1 : Op N) := by
  obtain ⟨hg, hd⟩ := zero_sums hN hb hl hs
  have hn (i : Fin N) := Set.Ioo_subset_Icc_self (fermi_mem β i)
  have h (k : ι) := ring_rate hn (show m < N by omega) (hl k)
  intro k
  apply zero_rates_scalar (fermi_mem β) (hl k)
  · intro x
    exact (sum_eq_zero_iff_of_nonneg (fun l _ => (h l).2.2.1 x)).mp (hg x) k (mem_univ k)
  · intro x
    exact (sum_eq_zero_iff_of_nonneg (fun l _ => (h l).2.2.2.1 x)).mp (hd x) k (mem_univ k)

/-- v7 Theorem 3.8. Each jump may live on its own translated arc.
The density is the normalized matrix exponential of the periodic hopping matrix. -/
theorem finite_ring_no_go (hN : 4*m+2 ≤ N) {β : ℝ} (hb : 0 < β)
    (H' : Op N) (_hH : star H' = H') (j : ι → Op N)
    (hl : ∀ k, ∃ x₀ : Fin N, j k ∈ arcAlg m x₀)
    (hs : total H' j (gibbs β (ham N)) = 0) :
    ∀ k, ∃ z : ℂ, j k = z • (1 : Op N) := by
  choose x₀ hx using hl
  exact ring_scalar hN hb hx hs

end PriceOfLocality.RingCAR
