import PriceOfLocality.C6Cell

/-! Measurable symbols on the momentum circle with probability Haar measure.
The error uses the essential supremum, even at a discontinuity. -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter AddCircle

scoped instance momentum_period : Fact (0 < 2*π) := ⟨two_pi_pos⟩

abbrev Momentum := AddCircle (2*π)
abbrev haar : Measure Momentum := haarAddCircle
abbrev WaveSpace := Lp ℂ 2 haar

def momentum (n : ℝ → ℝ) : Momentum → ℝ := liftIoc (2*π) (-π) n

def chainError (n p : ℝ → ℝ) :=
  essSup (fun t => |momentum n t - momentum p t|) haar

variable {n p : ℝ → ℝ}

theorem lifted_period {T : ℝ} [Fact (0 < T)] (a : ℝ)
    (hn : Function.Periodic n T) (x : ℝ) : liftIoc T a n (x:AddCircle T) = n x := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ioc (Fact.out : 0 < T) x a
  have he : ((x-k • T : ℝ):AddCircle T) = (x:AddCircle T) := by
    have h : k • (T:AddCircle T) = 0 :=
      (congrArg (fun u : AddCircle T => k • u) (AddCircle.coe_period T)).trans (smul_zero k)
    exact (congrArg (fun u : AddCircle T => (x:AddCircle T)-u) h).trans (sub_zero _)
  rw [←he,liftIoc_coe_apply hk,hn.sub_zsmul_eq]

theorem momentum_coe (hn : symbol n) (x : ℝ) : momentum n (x:Momentum) = n x :=
  lifted_period (-π) hn.1 x

theorem momentum_mem (hn : symbol n) (t : Momentum) : momentum n t ∈ Icc (0:ℝ) 1 :=
  hn.2.2 _

theorem momentum_meas (hn : symbol n) :
    AEStronglyMeasurable (fun t => (momentum n t:ℂ)) haar := by
  have hf : MemLp (fun x => (n x:ℂ)) 2 (volume.restrict (Ioc (-π) (-π+2*π))) := by
    apply MemLp.of_bound
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hn.2.1.restrict.aestronglyMeasurable) 1
    exact Eventually.of_forall fun x => by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn.2.2 x).1]
      exact (hn.2.2 x).2
  exact hf.memLp_liftIoc.haarAddCircle.aestronglyMeasurable

theorem momentum_integrable (hn : symbol n) : Integrable (momentum n) haar := by
  have hm : AEStronglyMeasurable (momentum n) haar :=
    Complex.continuous_re.comp_aestronglyMeasurable (momentum_meas hn)
  refine (MemLp.of_bound (p := 1) hm 1 (Eventually.of_forall fun t => ?_)).integrable le_rfl
  rw [Real.norm_eq_abs,abs_of_nonneg (momentum_mem hn t).1]
  exact (momentum_mem hn t).2

theorem chainError_bound (hn : symbol n) (hp : symbol p) :
    ∀ᵐ t ∂haar, |momentum n t - momentum p t| ≤ chainError n p := by
  apply ae_le_essSup
  apply isBoundedUnder_of_eventually_le (a := (1:ℝ))
  apply Eventually.of_forall
  intro t
  obtain ⟨h₁,h₂⟩ := momentum_mem hn t
  obtain ⟨h₃,h₄⟩ := momentum_mem hp t
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem chainError_nonneg (hn : symbol n) (hp : symbol p) : 0 ≤ chainError n p := by
  obtain ⟨_,h⟩ := (chainError_bound hn hp).exists
  exact (abs_nonneg _).trans h

theorem chainError_le {c : ℝ}
    (h : ∀ᵐ t ∂haar, |momentum n t - momentum p t| ≤ c) :
    chainError n p ≤ c :=
  limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (Eventually.of_forall fun _ => abs_nonneg _)) h

end PriceOfLocality.Chain
