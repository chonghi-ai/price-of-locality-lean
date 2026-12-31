import PriceOfLocality.JOdd

/-! Lemmas for the two branches of the construction in Theorem 2.1. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Polynomial Filter Topology

theorem error_margin {δ₀ δ : ℝ} (hδ : δ₀ < δ) :
    ∃ Y : ℝ, ∀ x : ℝ, Y ≤ x → 1/x^2 < δ-δ₀ := by
  have h : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  exact eventually_atTop.mp ((h.const_div_atTop (1:ℝ)).eventually_lt_const
    (sub_pos.mpr hδ))

theorem direct_choice {x β C : ℝ} {m : ℕ}
    (hx : 1 ≤ x) (hm : 1 ≤ m) (hc : 1 ≤ C)
    (he : exp x = β/m) (hsmall : (m:ℝ) ≤ C*x) :
    1 ≤ β ∧ β ≤ (3*π*C/2)*exp x*x := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm'
  have hmx : β = exp x * m := ((eq_div_iff hm0.ne').mp he).symm
  have he1 := Real.one_le_exp_iff.mpr (zero_le_one.trans hx)
  have hC : C ≤ 3*π*C/2 := by nlinarith [Real.pi_gt_three]
  rw [hmx]
  refine ⟨one_le_mul_of_one_le_of_one_le he1 hm', ?_⟩
  rw [mul_right_comm _ (exp x) x,mul_comm _ (exp x)]
  exact mul_le_mul_of_nonneg_left
    (hsmall.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hx))) (exp_pos x).le

theorem scaled_choice {x β C δ₀ δ : ℝ} {m : ℕ}
    (hx : 1 ≤ x) (hm : 1 ≤ m) (hc : 1 ≤ C) (hb : 0 < β)
    (he : exp x = β/m) (hlarge : C*x < m) (heps : 1/x^2 < δ-δ₀) :
    let J := oddOrder (m/(C*x))
    let b := π*β/(2*J)
    Odd J ∧ (J:ℝ)*(C*x) ≤ m ∧ 1 ≤ b ∧ b ≤ (3*π*C/2)*exp x*x ∧
      δ₀ + (J:ℝ)^2/β^2 < δ := by
  have hx0 := zero_lt_one.trans_le hx
  have hc0 := zero_lt_one.trans_le hc
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let J := oddOrder (m/(C*x))
  obtain ⟨ho,hw,_,hl⟩ := oddOrder_spec ((one_lt_div (mul_pos hc0 hx0)).mpr hlarge)
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr ho.pos
  obtain ⟨hb1,hb2,herr⟩ := large_scale hx0 hm0 hb hc0 he hj hl hw
  have hex := Real.one_le_exp_iff.mpr hx0.le
  have hc' : 1 ≤ π*C/2 := by nlinarith [Real.pi_gt_three]
  have hden := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc (n := 2))
    (one_le_pow₀ hex (n := 2))
  have he' := herr.trans (one_div_le_one_div_of_le (by positivity : 0 < x^2)
    (le_mul_of_one_le_left (sq_nonneg _) hden))
  exact ⟨ho,(le_div_iff₀ (mul_pos hc0 hx0)).mp hw,
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc' hex) hx).trans hb1,
    hb2, by change δ₀ + (J:ℝ)^2/β^2 < δ; linarith⟩

theorem degree_after_trade {J n m : ℕ} {A C x : ℝ} (hx : 0 < x) (hA : 2*A ≤ C)
    (hj : (J:ℝ)*(C*x) ≤ m) (hn : (n:ℝ) ≤ A*x) : (2*J-1)*n ≤ m := by
  apply (Nat.mul_le_mul_right n (Nat.sub_le (2*J) 1)).trans
  have he : (2:ℝ)*J*n ≤ m := calc
    _ ≤ 2*J*(A*x) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = (J:ℝ)*(2*A*x) := by ring
    _ ≤ J*(C*x) := by gcongr
    _ ≤ m := hj
  exact_mod_cast he

end PriceOfLocality.Joint
