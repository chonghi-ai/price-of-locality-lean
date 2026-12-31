import PriceOfLocality.W6Indicator

/-! Covariance on ℓ²(ℤ), transported by the complete Fourier basis. In
a(f) the annihilation coefficients are the conjugates of f. -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter
open scoped InnerProductSpace
variable {n p : ℝ → ℝ}

abbrev SiteSpace := lp (fun _ : ℤ => ℂ) 2
def toSites : WaveSpace ≃ₗᵢ[ℂ] SiteSpace := fourierBasis.repr
def siteVec (j : ℤ) : SiteSpace := lp.single 2 j 1

def siteCov (hn : symbol n) : SiteSpace →L[ℂ] SiteSpace :=
  toSites.toLinearIsometry.toContinuousLinearMap.comp
    ((multiplier hn).comp toSites.symm.toLinearIsometry.toContinuousLinearMap)

theorem siteCov_apply (hn : symbol n) (f : SiteSpace) :
    siteCov hn f = toSites (multiplier hn (toSites.symm f)) := rfl

theorem site_inner (hn : symbol n) (f g : SiteSpace) :
    ⟪f,siteCov hn g⟫_ℂ = ⟪toSites.symm f,multiplier hn (toSites.symm g)⟫_ℂ := by
  rw [siteCov_apply,← toSites.symm.inner_map_map,toSites.symm_apply_apply]

theorem toWave_site (j : ℤ) : toSites.symm (siteVec j) = plane j := by
  rw [toSites,siteVec,HilbertBasis.repr_symm_single,plane_basis]

theorem site_entry (hn : symbol n) (i j : ℤ) :
    ⟪siteVec i,siteCov hn (siteVec j)⟫_ℂ = four n (j-i) := by
  rw [site_inner,toWave_site,toWave_site,multiplier_entry]

theorem star_site (j : ℤ) : star (siteVec j) = siteVec j := by
  ext i
  simp only [siteVec,lp.star_apply,lp.coeFn_single]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

def occupation (hn : symbol n) (f : SiteSpace) := (⟪star f,siteCov hn (star f)⟫_ℂ).re

theorem occupation_mem (hn : symbol n) (f : SiteSpace) :
    occupation hn f ∈ Icc 0 (‖f‖^2) := by
  rw [occupation,site_inner]
  simpa only [LinearIsometryEquiv.norm_map,norm_star] using rayleigh_mem hn (toSites.symm (star f))

theorem occupation_local (hn : symbol n) {k : ℕ} (x : Fin k → ℤ) (f : Fin k → ℂ) :
    occupation hn (∑ i, f i • siteVec (x i)) =
      (∑ i, ∑ j, f i * star (f j) * four n (x j-x i)).re := by
  rw [occupation,site_inner]
  have he : toSites.symm (star (∑ i, f i • siteVec (x i))) =
      packet x (fun i => star (f i)) := by
    simp only [star_sum,star_smul,star_site,map_sum,map_smul,toWave_site,packet]
  simp only [he,packet_form,multiplier_entry,star_star]

theorem occupation_diff (hn : symbol n) (hp : symbol p) (f : SiteSpace) :
    occupation hn f - occupation hp f =
      (⟪toSites.symm (star f),(multiplier hn - multiplier hp) (toSites.symm (star f))⟫_ℂ).re := by
  rw [occupation,occupation,site_inner,site_inner,ContinuousLinearMap.sub_apply,
    inner_sub_right,Complex.sub_re]

end PriceOfLocality.Chain
