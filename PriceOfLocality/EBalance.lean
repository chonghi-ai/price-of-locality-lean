import PriceOfLocality.EArc
import PriceOfLocality.FGibbs

/-! Only the total generator is tested. No termwise stationarity condition. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N m : ℕ} [NeZero N] {ι : Type} [Fintype ι]

def gainSum (m : ℕ) (n : Fin N → ℝ) (x₀ : ι → Fin N) (j : ι → Op N) (x : ℝ) :=
  ∑ k, gain m n (x₀ k) (j k) x

def lossSum (m : ℕ) (n : Fin N → ℝ) (x₀ : ι → Fin N) (j : ι → Op N) (x : ℝ) :=
  ∑ k, loss m n (x₀ k) (j k) x

theorem balance_product (hm : m < N) {n : Fin N → ℝ}
    (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    {H : Op N} {x₀ : ι → Fin N} {j : ι → Op N}
    (hl : ∀ k, j k ∈ arcAlg m (x₀ k)) (hs : total H j (density n) = 0) (i : Fin N) :
    gainSum m n x₀ j (angle i) * (1 - n i) = lossSum m n x₀ j (angle i) * n i := by
  have ht := stationary_test hs (number_comm n i)
  have e : (N : ℂ) * (∑ k, ev (density n) (adjD (j k) (star (ann i)*ann i))) = 0 :=
    by rw [ht,mul_zero]
  rw [Finset.mul_sum] at e
  have ht' (k : ι) := (ring_rate hn hm (hl k)).2.2.2.2 i
  simp only [ht',← Complex.ofReal_sum, sum_sub_distrib, ← sum_mul,
    Complex.ofReal_eq_zero,sub_eq_zero] at e
  exact e

theorem balance_gibbs (hm : m < N) {β : ℝ} {H : Op N}
    {x₀ : ι → Fin N} {j : ι → Op N}
    (hl : ∀ k, j k ∈ arcAlg m (x₀ k)) (hs : total H j (gibbs β (ham N)) = 0) (i : Fin N) :
    lossSum m (fermi β) x₀ j (angle i) =
      Real.exp (2*β*Real.cos (angle i)) * gainSum m (fermi β) x₀ j (angle i) := by
  rw [gibbs_eq] at hs
  have hb := balance_product hm (n := fermi β)
    (fun i => Set.Ioo_subset_Icc_self (fermi_mem β i)) hl hs i
  have h : 0 < 1 + Real.exp (2*β*Real.cos (angle i)) := by positivity
  rw [fermi] at hb
  field_simp at hb
  linear_combination -hb

end PriceOfLocality.RingCAR
