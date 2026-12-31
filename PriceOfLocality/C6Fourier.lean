import PriceOfLocality.C6Approx

/-! Fourier inversion for continuous representatives in the convention
used here.  Vanishing of every coefficient suffices without a separate
summability hypothesis on the occupation symbol. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real MeasureTheory

theorem circle_char (k : ℤ) (x : ℝ) :
    fourier k (x:AddCircle (2*π)) = charW k x := by
  rw [fourier_coe_apply,charW,wave]
  congr 1
  push_cast
  have hn : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

theorem inversion {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (hc : Continuous f)
    (hs : Summable (four f)) (x : ℝ) :
    HasSum (fun d : ℤ => four f d * charW (-d) x) (f x:ℂ) := by
  letI : Fact (0 < 2*π) := ⟨by positivity⟩
  let h := hp.comp Complex.ofReal
  have hcont : Continuous h.lift := by
    apply (continuous_coinduced_dom (f := fun x : ℝ => (x : AddCircle (2*π)))).mpr
    exact Complex.continuous_ofReal.comp hc
  let g : C(AddCircle (2*π),ℂ) := ⟨h.lift,hcont⟩
  have he (y : ℝ) : g (y:AddCircle (2*π)) = (f y:ℂ) := h.lift_coe y
  have e (k : ℤ) : fourierCoeff g k = four f (-k) := by
    rw [fourierCoeff_eq_intervalIntegral g k (-π),show -π+2*π=π by ring]
    simp only [he,circle_char,smul_eq_mul,four,mul_comm (charW _ _),Complex.real_smul,
      one_div,Complex.ofReal_inv]
  have hsum : Summable (fourierCoeff g) := by
    rw [funext e]
    exact hs.comp_injective neg_injective
  have u := (Equiv.neg ℤ).hasSum_iff.mpr
    (has_pointwise_sum_fourier_series_of_summable (f:=g) hsum (x:AddCircle (2*π)))
  simpa only [Function.comp_def,e,Equiv.neg_apply,neg_neg,smul_eq_mul,circle_char,he] using u

theorem four_unique {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (hc : Continuous f)
    (h : ∀ d, four f d = 0) : ∀ x, f x = 0 := by
  have hs : Summable (four f) := summable_of_ne_finset_zero (s:=∅) fun d _ => h d
  intro x
  have hu := inversion hp hc hs x
  simp only [h,zero_mul] at hu
  exact Complex.ofReal_eq_zero.mp (hu.unique hasSum_zero)

end PriceOfLocality.Chain
