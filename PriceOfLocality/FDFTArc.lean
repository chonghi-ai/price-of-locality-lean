import PriceOfLocality.FDFTOrtho

/-! Graded differences in a local arc. The two phases have opposite signs. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Finset Fin.NatCast

variable {N : ℕ}

theorem forward_star (a : Fin N → Op N) (i : Fin N) :
    ∑ x, coeff i x • star (site a x) = star (a i) := by
  simpa only [star_sum, star_smul, star_star] using congrArg star (forward a i)

theorem fourier_difference {f : Fin N → ℂ} {T : Fin N → Op N} {c : Op N}
    (A B : Op N) (h : ∑ x, f x • T x = c) :
    c * A - B * c = ∑ x, f x • (T x * A - B * T x) := by
  rw [← h, sum_mul, mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, sum_sub_distrib]

variable [NeZero N]

theorem arc_sum {m : ℕ} (hm : m < N) (x₀ : Fin N)
    (f : Fin N → ℂ) (g : Fin (m+1) → ℂ) (u : Fin N → Op N)
    (hf : ∀ j : Fin (m+1), f (x₀ + (j.val : Fin N)) = f x₀ * g j)
    (hout : ∀ x : Fin N, (∀ j : Fin (m+1), x ≠ x₀ + (j.val : Fin N)) → u x = 0) :
    ∑ x, f x • u x = f x₀ • ∑ j : Fin (m+1), g j • u (x₀ + (j.val : Fin N)) := by
  let e : Fin (m+1) → Fin N := fun j => x₀ + (j.val : Fin N)
  have he : Function.Injective e := by
    intro j k hjk
    have ht := congrArg Fin.val (add_left_cancel (show x₀ + (j.val:Fin N) = x₀ + (k.val:Fin N) from hjk))
    rw [Fin.val_cast_of_lt (show j.val < N by omega),
      Fin.val_cast_of_lt (show k.val < N by omega)] at ht
    exact Fin.ext ht
  rw [smul_sum]
  symm
  apply Fintype.sum_of_injective e he
  · intro x hx
    have hzero := hout x (fun j hj => hx ⟨j, hj.symm⟩)
    rw [hzero, smul_zero]
  · intro j
    simp only [e, hf, smul_smul]

theorem arc_ann (a : Fin N → Op N) (i x₀ : Fin N) (A B : Op N) {m : ℕ} (hm : m < N)
    (hout : ∀ x : Fin N, (∀ j : Fin (m+1), x ≠ x₀ + (j.val : Fin N)) →
      site a x * A - B * site a x = 0) :
    a i * A - B * a i = star (coeff i x₀) • ∑ j : Fin (m+1),
      wave (-(angle i * j.val)) •
        (site a (x₀ + (j.val : Fin N)) * A - B * site a (x₀ + (j.val : Fin N))) := by
  rw [fourier_difference A B (forward a i)]
  apply arc_sum hm x₀ (fun x => star (coeff i x)) (fun j => wave (-(angle i * j.val))) _ _ hout
  intro j
  dsimp only
  rw [coeff_shift, star_mul, wave_star, mul_comm]

theorem arc_cre (a : Fin N → Op N) (i x₀ : Fin N) (A B : Op N) {m : ℕ} (hm : m < N)
    (hout : ∀ x : Fin N, (∀ j : Fin (m+1), x ≠ x₀ + (j.val : Fin N)) →
      star (site a x) * A - B * star (site a x) = 0) :
    star (a i) * A - B * star (a i) = coeff i x₀ • ∑ j : Fin (m+1),
      wave (angle i * j.val) •
        (star (site a (x₀ + (j.val : Fin N))) * A - B * star (site a (x₀ + (j.val : Fin N)))) := by
  rw [fourier_difference A B (forward_star a i)]
  exact arc_sum hm x₀ (coeff i) (fun j => wave (angle i * j.val))
    (fun x => star (site a x) * A - B * star (site a x)) (fun j => coeff_shift i x₀ j.val) hout

end PriceOfLocality.RingCAR
