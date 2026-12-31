import PriceOfLocality.LFirst
/-! Both bounds of (5.5), with the signed first moment retained. -/
noncomputable section
namespace PriceOfLocality.Lower
open Real Polynomial ComplexConjugate

theorem first_bound {B : ℝ[X]} {m : ℕ} (hm : B.natDegree ≤ m)
    (hb : ∀ t ∈ band, |B.eval t| ≤ 1) (h0 : 0 < B.eval 0) {R : ℝ} (hR : 0 < R) :
    ‖((far (rootsC B) R).map (fun w => w⁻¹)).sum‖ ≤
      2*m + (2*height B - 2*mass (rootsC B) R + count (rootsC B) R)/R ∧
    2*(m:ℝ) + (2*height B - 2*mass (rootsC B) R + count (rootsC B) R)/R ≤
      (2+exp 1)*m + 3*height B/R := by
  have h := moment_upper (profile_integrable h0 hR) (profile_le hm hb hR)
  rw [jensen_formula h0 hR] at h
  constructor
  · rw [first_moment h0 hR]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_div,norm_div,norm_neg,Complex.norm_two,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    apply (add_le_add (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/R))
      (div_le_div_of_nonneg_right (near_conj_bound (rootsC B) hR) (sq_nonneg R))).trans
    apply le_of_eq
    field_simp
    ring
  · have hn := mass_nonneg (rootsC_ne h0) hR
    have hc := jensen_count hm hb h0 R hR
    calc
      _ ≤ 2*m + (2*height B + (height B + exp 1*m*R))/R := by
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add
          (sub_le_self _ (by positivity)) hc) hR.le)
      _ = _ := by field_simp; ring

end PriceOfLocality.Lower
