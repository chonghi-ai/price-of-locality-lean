import PriceOfLocality.FTrigScale

/-! Frequency differences in the Gram form range from -m to m. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Real Finset
variable {N m : ℕ}

theorem trig_finite {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i, Trig m (f i)) : Trig m (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Trig.sin 0 (Nat.zero_le m)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact Trig.add (h i) ih

theorem trig_reflect {f : ℝ → ℝ} (h : Trig m f) : Trig m (fun x => f (-x)) := by
  induction h with
  | cos k hk => simpa only [mul_neg,cos_neg] using Trig.cos k hk
  | sin k hk =>
    simp only [mul_neg,sin_neg]
    simpa only [neg_one_mul] using Trig.scale (Trig.sin k hk) (-1)
  | add _ _ ih ih' => exact Trig.add ih ih'
  | scale _ a ih => exact Trig.scale ih a

theorem trig_wave (z : ℂ) {k : ℕ} (hk : k ≤ m) :
    Trig m (fun x => (wave (k*x) * z).re) := by
  have he : (fun x : ℝ => (wave (k*x) * z).re) =
      fun x : ℝ => z.re * cos (k*x) + (-z.im) * sin (k*x) := by
    funext x
    rw [Complex.mul_re, wave, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [he]
  exact Trig.add (Trig.scale (Trig.cos k hk) _) (Trig.scale (Trig.sin k hk) _)

theorem trig_difference (z : ℂ) (i j : Fin (m+1)) :
    Trig m (fun x => ((star (wave (x*i.val)) * wave (x*j.val)) * z).re) := by
  simp only [wave_star, ← wave_add]
  rcases le_total i.val j.val with h|h
  · have he (x : ℝ) : -(x*i.val) + x*j.val = ((j.val-i.val : ℕ) : ℝ)*x := by
      rw [Nat.cast_sub h]
      ring
    simp only [he]
    exact trig_wave z (by omega)
  · have he (x : ℝ) : -(x*i.val) + x*j.val = ((i.val-j.val : ℕ) : ℝ)*(-x) := by
      rw [Nat.cast_sub h]
      ring
    simp only [he]
    exact trig_reflect (trig_wave z (by omega : i.val-j.val ≤ m))

theorem trig_square (ρ : Op N) (U : Fin (m+1) → Op N) :
    Trig m (fun x => square ρ (amp U x)) := by
  simp only [square, amp, star_sum, star_smul, sum_mul, mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ev_sum, ev_smul, Complex.re_sum]
  apply trig_finite
  intro i
  apply trig_finite
  intro j
  simpa only [mul_comm (star _) (wave _)] using trig_difference (ev ρ (star (U j) * U i)) j i

theorem trig_square_neg (ρ : Op N) (U : Fin (m+1) → Op N) :
    Trig m (fun x => square ρ (amp U (-x))) :=
  trig_reflect (trig_square ρ U)

end PriceOfLocality.RingCAR
