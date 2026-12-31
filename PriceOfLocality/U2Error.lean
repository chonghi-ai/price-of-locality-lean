import PriceOfLocality.U2Core

/-! Equation (6.5). A direct exponential comparison proves the
occupation estimate without any loss in its constant. -/
noncomputable section
namespace PriceOfLocality.U2

open Real

def occupation (y : ℝ) : ℝ := (1 + exp y)⁻¹

theorem occupation_diff {a b : ℝ} (hab : a ≤ b) :
    |occupation b - occupation a| ≤ (b-a)*exp (-a) ∧
    |occupation b - occupation a| ≤ exp (-a) := by
  have ha := exp_pos a
  have hb := exp_pos b
  have he := exp_le_exp.mpr hab
  have hf : occupation b ≤ occupation a := by
    simpa only [one_div,occupation] using
      one_div_le_one_div_of_le (by positivity : 0 < 1 + exp a) (add_le_add_right he 1)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hf)]
  have h' : occupation a - occupation b ≤ exp (-a) - exp (-b) := by
    calc
      occupation a - occupation b =
          (exp b - exp a) / ((1 + exp a)*(1 + exp b)) := by
        unfold occupation
        field_simp
        ring
      _ ≤ (exp b - exp a)/(exp a*exp b) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr he) (mul_pos ha hb) (by nlinarith)
      _ = exp (-a) - exp (-b) := by
        rw [exp_neg,exp_neg]
        field_simp
  have h0 := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos (-a)).le
  rw [← exp_add, show -a+(a-b) = -b by ring] at h0
  exact ⟨h'.trans (by linarith only [h0]),h'.trans (sub_le_self _ (exp_pos _).le)⟩

theorem cubic_exp_bound {x : ℝ} (hx : 0 ≤ x) :
    x^3 * exp (-(2*x)) ≤ (3/2)^3 * exp (-3) := by
  have ha : x ≤ (3/2)*exp (2*x/3-1) := by linarith [add_one_le_exp (2*x/3-1)]
  have hpow := pow_le_pow_left₀ hx ha 3
  refine (mul_le_mul_of_nonneg_right hpow (exp_pos (-(2*x))).le).trans_eq ?_
  rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

theorem edge_error {s : Multiset ℝ} {Z x : ℝ}
    (hs : ∀ z ∈ s, Z ≤ z) (hn : recipSum s = 1/2) (hx : 0 ≤ x) (hxZ : x < Z) :
    |occupation (ell s x) - occupation (2*x)| ≤ max (3*exp (-3)/Z^2) (exp (-Z)) := by
  have hZ := hx.trans_lt hxZ
  obtain ⟨hlo,hhi,hc⟩ := edge_bounds hs hn hx hxZ
  obtain ⟨ha,hb⟩ := occupation_diff (sub_nonneg.mp hlo)
  by_cases hsmall : x ≤ Z/2
  · apply le_max_of_le_left
    have hratio : (3/4 : ℝ) ≤ 1-x^2/Z^2 := by
      have : x^2/Z^2 ≤ 1/4 := by
        rw [div_le_iff₀ (by positivity : 0 < Z^2)]
        nlinarith [sq_le_sq₀ hx (by positivity : 0 ≤ Z/2) |>.mpr hsmall]
      linarith
    have hcs : 0 ≤ cubicSum s := by
      unfold cubicSum
      apply Multiset.sum_nonneg
      intro v hv
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
      exact pow_nonneg (inv_nonneg.mpr (hZ.le.trans (hs z hz))) _
    have hbound : ell s x - 2*x ≤ (16/9)*x^3*(1/(2*Z^2)) := by
      refine hhi.trans ?_
      calc
        _ ≤ (4/3)*(x^3*cubicSum s)/(3/4) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hratio
        _ = (16/9)*x^3*cubicSum s := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    calc
      _ ≤ (16/9)*x^3*(1/(2*Z^2))*exp (-(2*x)) :=
        ha.trans (mul_le_mul_of_nonneg_right hbound (exp_pos _).le)
      _ = (16/9)*(1/(2*Z^2))*(x^3*exp (-(2*x))) := by ring
      _ ≤ (16/9)*(1/(2*Z^2))*((3/2)^3*exp (-3)) :=
        mul_le_mul_of_nonneg_left (cubic_exp_bound hx) (by positivity)
      _ = _ := by ring
  · exact le_max_of_le_right (hb.trans (exp_le_exp.mpr (by linarith)))

/-- Lemma 6.3, equations (6.4) and (6.5), for all 0 ≤ x < Z. -/
theorem normalized_core {s : Multiset ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hs : ∀ z ∈ s, Z ≤ z) (hn : recipSum s = 1/2) :
    cubicSum s ≤ 1/(2*Z^2) ∧ ∀ x : ℝ, 0 ≤ x → x < Z →
      0 ≤ ell s x - 2*x ∧ ell s x - 2*x ≤ (4/3)*(x^3*cubicSum s)/(1-x^2/Z^2) ∧
      |occupation (ell s x) - occupation (2*x)| ≤ max (3*exp (-3)/Z^2) (exp (-Z)) := by
  refine ⟨(edge_bounds hs hn le_rfl hZ).2.2,fun x hx hxZ => ?_⟩
  obtain ⟨hl,hu,_⟩ := edge_bounds hs hn hx hxZ
  exact ⟨hl,hu,edge_error hs hn hx hxZ⟩

end PriceOfLocality.U2
