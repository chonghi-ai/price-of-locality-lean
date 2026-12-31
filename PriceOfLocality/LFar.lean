import PriceOfLocality.LFarEstimate

/-! The uniform form (5.7) of Lemma 5.3. The inputs of this file are
precisely the count and moment bounds from Lemmas 5.1 and 5.2. -/
noncomputable section
namespace PriceOfLocality.Lower

theorem far_exp_upper : Real.exp 1 ≤ 2.72 := by
  apply (Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1) le_rfl (by decide : 0 < 6)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem far_constants {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ 1/2) :
    2*(2+Real.exp 1) + 4*Real.exp 1/3*a^2 ≤ 10.35 ∧ 6+8/9*a^2 ≤ 6.23 := by
  have hs := pow_le_pow_left₀ ha hh 2
  have ht := mul_le_mul_of_nonneg_left hs (Real.exp_pos 1).le
  constructor
  · linarith only [ht, far_exp_upper]
  · linarith only [hs]

theorem far_alpha_bounds {Y ρ η : ℝ} (hY : 0 ≤ Y) (hρ : 0 < ρ) (hη : 0 < η) :
    0 < alpha Y ρ η ∧ alpha Y ρ η ≤ 1/2 ∧
    alpha Y ρ η * (6.23*Y + 10.35*ρ) ≤ η := by
  have hd : 0 < 6.23*Y + 10.35*ρ := by positivity
  exact ⟨lt_min (by norm_num) (div_pos hη hd), min_le_left _ _,
    (le_div_iff₀ hd).mp (min_le_right _ _)⟩

theorem far_envelope {Y m R a ρ : ℝ} (hY : 0 ≤ Y) (hm : 0 ≤ m) (hR : 0 < R)
    (hmR : m*R ≤ ρ) (ha : 0 ≤ a) (hh : a ≤ 1/2) :
    2*(a*R)*((2+Real.exp 1)*m + 3*Y/R) +
      (8/9)*(a*R)^3*(Y/R^3 + 3*Real.exp 1*m/(2*R^2)) ≤
      a*(6.23*Y + 10.35*ρ) := by
  obtain ⟨h₁, h₂⟩ := far_constants ha hh
  calc
    _ = a*((6+8/9*a^2)*Y + (2*(2+Real.exp 1) + 4*Real.exp 1/3*a^2)*(m*R)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right h₂ hY)
        (mul_le_mul h₁ hmR (mul_nonneg hm hR.le) (by norm_num))) ha

theorem far_symmetry {s : Multiset ℂ} {m : ℕ} {Y R ρ η t : ℝ}
    (hcount : ∀ u : ℝ, 0 < u → (count s u : ℝ) ≤ Y + Real.exp 1*m*u)
    (hmoment : ‖((far s R).map (fun z => z⁻¹)).sum‖ ≤ (2+Real.exp 1)*m + 3*Y/R)
    (hY : 0 ≤ Y) (hρ : 0 < ρ) (hρm : ρ ≤ (m:ℝ)) (hη : 0 < η)
    (hR : 0 < R) (hRm : R ≤ ρ/m) (ht : |t| ≤ alpha Y ρ η*R) :
    |Real.log (‖factors (far s R) t‖ / ‖factors (far s R) (-(t:ℂ))‖)| ≤ η := by
  obtain ⟨ha, hh, he⟩ := far_alpha_bounds hY hρ hη
  have hτ : alpha Y ρ η*R ≤ R/2 := by linarith only [mul_le_mul_of_nonneg_right hh hR.le]
  have hm := hρ.trans_le hρm
  have hmR : (m:ℝ)*R ≤ ρ := by
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp hRm
  apply (far_estimate hcount hR hτ ht).trans
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hmoment (by positivity)) _).trans
    ((far_envelope hY hm.le hR hmR ha.le hh).trans he)

end PriceOfLocality.Lower
