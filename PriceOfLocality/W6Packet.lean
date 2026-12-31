import PriceOfLocality.W6Lattice

/-! The site operator norm and the supremum over all unit wave packets
equal the essential symbol error. The supremum need not be attained. -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter ComplexConjugate
open scoped InnerProductSpace
variable {n p : ℝ → ℝ}

theorem unit_forms (hn : symbol n) (hp : symbol p) {c : ℝ}
    (h : ∀ u : WaveSpace, ‖u‖ = 1 →
      |(⟪u,(multiplier hn - multiplier hp) u⟫_ℂ).re| ≤ c) :
    chainError n p ≤ c := by
  apply error_of_forms hn hp
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hpos := norm_pos_iff.mpr hu
  let a : ℂ := ((‖u‖⁻¹ : ℝ):ℂ)
  have ha : ‖a • u‖ = 1 := by
    rw [norm_smul,show ‖a‖ = ‖u‖⁻¹ by
      rw [show a = ((‖u‖⁻¹ : ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)],inv_mul_cancel₀ hpos.ne']
  have hh := h _ ha
  rw [map_smul,inner_smul_left,inner_smul_right,
    show conj a = a from Complex.conj_ofReal _,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hpos)] at hh
  field_simp at hh
  exact hh.trans_eq (mul_comm _ _)

def packetErrors (hn : symbol n) (hp : symbol p) : Set ℝ :=
  {r | ∃ f : SiteSpace, ‖f‖ = 1 ∧ r = |occupation hn f - occupation hp f|}

theorem packet_lub (hn : symbol n) (hp : symbol p) :
    IsLUB (packetErrors hn hp) (chainError n p) := by
  constructor
  · rintro _ ⟨f,hf,rfl⟩
    rw [occupation_diff]
    simpa only [LinearIsometryEquiv.norm_map,norm_star,hf,one_pow,mul_one,operator_error] using
      rayleigh_bound (multiplier hn - multiplier hp) (toSites.symm (star f))
  · intro c hc
    apply unit_forms hn hp
    intro u hu
    have h : |occupation hn (star (toSites u)) - occupation hp (star (toSites u))| ≤ c :=
      hc ⟨_,by rw [norm_star,LinearIsometryEquiv.norm_map,hu],rfl⟩
    rwa [occupation_diff,star_star,toSites.symm_apply_apply] at h

theorem site_error (hn : symbol n) (hp : symbol p) :
    ‖siteCov hn - siteCov hp‖ = chainError n p := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (chainError_nonneg hn hp)
    intro f
    rw [ContinuousLinearMap.sub_apply,siteCov_apply,siteCov_apply,←map_sub,
      LinearIsometryEquiv.norm_map]
    have h := (multiplier hn - multiplier hp).le_opNorm (toSites.symm f)
    rwa [operator_error,ContinuousLinearMap.sub_apply,LinearIsometryEquiv.norm_map] at h
  · apply (packet_lub hn hp).2
    rintro _ ⟨f,hf,rfl⟩
    rw [occupation,occupation,←Complex.sub_re,←inner_sub_right,←ContinuousLinearMap.sub_apply]
    apply (Complex.abs_re_le_norm _).trans
    apply (norm_inner_le_norm _ _).trans
    rw [norm_star,hf,one_mul]
    simpa only [norm_star,hf,mul_one] using (siteCov hn - siteCov hp).le_opNorm (star f)

theorem packet_near (hn : symbol n) (hp : symbol p) {η : ℝ} (hη : 0 < η) :
    ∃ f : SiteSpace, ‖f‖ = 1 ∧ chainError n p - η < |occupation hn f - occupation hp f| := by
  by_contra! h
  have hi : chainError n p ≤ chainError n p - η := (packet_lub hn hp).2 (by
    rintro _ ⟨f,hf,rfl⟩
    exact h f hf)
  linarith

end PriceOfLocality.Chain
