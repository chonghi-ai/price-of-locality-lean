import PriceOfLocality.P6Jump
import PriceOfLocality.FTrig

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def sumRate (u : ι → Fin (m+1) → ℂ) (t : ℝ) := ∑ j, linRate (u j) t

theorem lin_trig (u : Fin (m+1) → ℂ) : Trig m (linRate u) := by
  have e (x : ℝ) : linRate u x = (star (ampl u x) * ampl u x).re := by
    rw [linRate,Complex.star_def,← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp only [funext e,ampl,star_sum,star_mul,sum_mul,mul_sum,Complex.re_sum]
  apply trig_finite
  intro i
  apply trig_finite
  intro j
  convert trig_difference (star (u j) * u i) j i using 1
  funext x
  congr 1
  ring

theorem sumRate_spec (u : ι → Fin (m+1) → ℂ) :
    Trig m (sumRate u) ∧ ∀ t, 0 ≤ sumRate u t :=
  ⟨trig_finite _ _ (fun i => lin_trig (u i)),
   fun _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _⟩

variable [NeZero N]

def translates (u : ι → Fin (m+1) → ℂ) (v : κ → Fin (m+1) → ℂ) :
    (ι × Fin N) ⊕ (κ × Fin N) → Op N :=
  Sum.elim (fun p => lin (u p.1) p.2) (fun p => star (lin (v p.1) p.2))

omit [Fintype ι] [Fintype κ] in
theorem translates_local (u : ι → Fin (m+1) → ℂ) (v : κ → Fin (m+1) → ℂ)
    (k : (ι × Fin N) ⊕ (κ × Fin N)) :
    ∃ x, translates u v k ∈ arcAlg m x := by
  cases k with
  | inl p => exact ⟨_, (lin_local (u p.1) p.2).1⟩
  | inr p => exact ⟨_, (lin_local (v p.1) p.2).2⟩

theorem translated_modes (u : ι → Fin (m+1) → ℂ) (v : κ → Fin (m+1) → ℂ)
    (e : Fin N → ℝ) (ρ : Op N) :
    total (modeH e) (translates u v) ρ =
      modeGen e (sumRate u ∘ angle) (sumRate v ∘ angle) ρ := by
  simp only [total,translates,Fintype.sum_sum_type, Fintype.sum_prod_type,Sum.elim_inl,
    Sum.elim_inr,lin_diss,lin_gain_diss,modeGen,Function.comp_apply,sumRate,Complex.ofReal_sum,
    sum_smul,sum_add_distrib]
  rw [sum_comm (γ := ι), sum_comm (γ := κ)]

theorem translated_stationary (u : ι → Fin (m+1) → ℂ) (v : κ → Fin (m+1) → ℂ)
    (e : Fin N → ℝ) (hp : ∀ i : Fin N, 0 < sumRate u (angle i) + sumRate v (angle i)) :
    total (modeH e) (translates u v)
      (density (occRate (sumRate u ∘ angle) (sumRate v ∘ angle))) = 0 := by
  rw [translated_modes]
  exact mode_stationary _ _ _ hp

end PriceOfLocality.RingCAR
