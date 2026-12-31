import PriceOfLocality.D6Scale

/-! The two families f and g in Section 7.2, indexed by a common sign.
Dividing every amplitude by √W gives 1 ± E₁ exactly. -/
noncomputable section
namespace PriceOfLocality.Dim
open Real Finset RingCAR
variable {D : ℕ} {s : ℝ}

def side (μ s : ℝ) : Option (Fin D) → Pt D → ℂ
  | none => fun _ => (√(|μ|-s*μ) : ℝ)
  | some i => fun x => 1 + (s:ℂ)*wave (x i)

theorem side_box (μ s : ℝ) (i : Option (Fin D)) : Box 0 1 (side μ s i) := by
  cases i with
  | none => exact Box.const _ le_rfl zero_le_one
  | some j =>
    have hj : Box 0 1 (fun x : Pt D => wave (x j)) := by
      simpa using coord_wave (k:=1) (l:=0) (r:=1) j (by norm_num) (by norm_num)
    exact (Box.const _ le_rfl zero_le_one).add (hj.scale _)

theorem side_edge (hs : |s| = 1) (x : ℝ) :
    Complex.normSq (1 + (s:ℂ)*wave x) = 2 + 2*s*cos x := by
  have hs' : s*s = 1 := by rw [← sq,← sq_abs,hs,one_pow]
  have hw : Complex.normSq (wave x) = 1 := by
    rw [Complex.normSq_eq_norm_sq,wave,Complex.norm_exp_ofReal_mul_I,one_pow]
  rw [add_comm,Complex.normSq_add,Complex.normSq_mul,hw,Complex.normSq_ofReal,hs',
    map_one,map_one,mul_one,mul_one,Complex.re_ofReal_mul,wave,Complex.exp_ofReal_mul_I_re]
  ring

theorem side_total (μ : ℝ) (hs : |s| = 1) (x : Pt D) :
    (∑ i : Option (Fin D), Complex.normSq (side μ s i x)) =
      width D μ + s*energy μ x := by
  have hs' : 0 ≤ |μ|-s*μ := by
    apply sub_nonneg.mpr
    exact (le_abs_self _).trans (by rw [abs_mul,hs,one_mul])
  rw [Fintype.sum_option]
  simp only [side, Complex.normSq_ofReal, Real.mul_self_sqrt hs',side_edge hs, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, width, energy]
  ring

theorem side_rate (hD : 1 ≤ D) (μ : ℝ) (hs : |s| = 1) :
    Rate 1 (D+1) (fun x : Pt D => 1 + s*scaled μ x) := by
  let a : ℝ := √(width D μ)⁻¹
  have ha : a*a = (width D μ)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr (width_pos hD μ).le)
  refine ⟨Option (Fin D), inferInstance,fun i x => (a:ℂ)*side μ s i x,
    by simp,fun i => ?_,fun x => ?_⟩
  · simpa only [Nat.cast_one] using (side_box μ s i).scale a
  · simp only [Complex.normSq_mul,Complex.normSq_ofReal,ha,← mul_sum,side_total μ hs,scaled]
    have hw := width_pos hD μ
    field_simp

end PriceOfLocality.Dim
