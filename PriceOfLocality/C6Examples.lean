import PriceOfLocality.C6RationalIff
import PriceOfLocality.C6Physical

/-! R4-L. Positive rates in both directions for a nonconstant rational
occupation; endpoint and interior constant symbols; thermal obstruction. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real Finset

def cosineOcc (x : ℝ) := (2+Real.cos x)/4

theorem cosine_interior : interior cosineOcc := by
  refine ⟨?_,?_,?_⟩
  · intro x
    simp only [cosineOcc,Real.cos_add_two_pi]
  · unfold cosineOcc
    fun_prop
  · intro x
    unfold cosineOcc
    exact ⟨by linarith [neg_one_le_cos x],by linarith [cos_le_one x]⟩

theorem cosine_nonconstant : ¬ ∃ c, ∀ x, cosineOcc x = c := by
  rintro ⟨c,h⟩
  have e := (h 0).trans (h π).symm
  norm_num [cosineOcc] at e

theorem cosine_rates :
    Trig 1 (fun x => 2+Real.cos x) ∧ Trig 1 (fun x => 2-Real.cos x) ∧
      ∀ x, 0 < 2+Real.cos x ∧ 0 < 2-Real.cos x ∧
        cosineOcc x * ((2-Real.cos x)+(2+Real.cos x)) = 2+Real.cos x := by
  have h : Trig 1 (fun _ => 2) := by simpa using (Trig.cos 0 (Nat.zero_le 1)).scale 2
  refine ⟨h.add cos_trig,?_,fun x => ⟨by linarith [neg_one_le_cos x],by linarith [cos_le_one x],?_⟩⟩
  · simpa only [neg_one_mul,sub_eq_add_neg] using h.add (cos_trig.scale (-1))
  · unfold cosineOcc
    ring

theorem chain_realization_rates {n : ℝ → ℝ} (hn : symbol n) {m : ℕ}
    (u v : Fin (m+1) → ℂ) (x : ℝ) :
    gainAll m n (linearPair u v) x = linRate v x ∧
      lossAll m n (linearPair u v) x = linRate u x := by
  obtain ⟨ha,hb,_,_⟩ := physical_rates hn u x
  obtain ⟨_,_,hc,hd⟩ := physical_rates hn v x
  simp [gainAll,lossAll,linearPair,ha,hb,hc,hd]

theorem cosine_realization :
    ∃ u v : Fin (1+1) → ℂ,
      (∀ b, linearPair u v b ∈ locAlg (win 1) ∧ twist (linearPair u v b) =
        -linearPair u v b ∧ ¬ Scalar (linearPair u v b)) ∧
      (∀ x, gainAll 1 cosineOcc (linearPair u v) x = 2+Real.cos x ∧
        lossAll 1 cosineOcc (linearPair u v) x = 2-Real.cos x ∧ linRate u x + linRate v x = 4) ∧
      stationaryEven cosineOcc 0 (linearPair u v) := by
  obtain ⟨hg,hl,h⟩ := cosine_rates
  obtain ⟨u,v,hu,hv,hpu,hpv,he⟩ := factor_rates hg hl h
  refine ⟨u,v,fun b => ⟨pair_local _ _ b,pair_odd _ _ b,pair_nonscalar hpu hpv b⟩,
    ?_,pair_stationary cosine_interior (fun x => add_pos (hpu x) (hpv x)) he⟩
  intro x
  obtain ⟨a,b⟩ := chain_realization_rates cosine_interior.symb u v x
  exact ⟨a.trans (hv x),b.trans (hu x),by rw [hu,hv];ring⟩

theorem cosine_rational : RationalOnCircle cosineOcc := by
  obtain ⟨u,v,h,_,he⟩ := cosine_realization
  obtain ⟨ha,hb,hc⟩ := zero_density_legal
  exact necessary cosine_interior ⟨Bool,inferInstance,0,linearPair u v,ha,hb,hc,
    fun b => loc_le _ (h b).1,⟨false,(h false).2.2⟩,he.twoPoint⟩

theorem thermal_nonrational (β : ℝ) (hb : 0 < β) :
    ¬ RationalOnCircle (thermalOcc β Real.cos) := by
  intro hr
  obtain ⟨_,_,_,_,_,_,_,hj,⟨i,hi⟩,hs⟩ := sufficient (thermal_interior cos_trig β) hr
  exact hi (all_scalar cos_trig cos_nonconst hb (by assumption) hj hs i)

theorem constant_symbols :
    symbol (fun _ => 0) ∧ symbol (fun _ => 1) ∧ interior (fun _ => 1/2) ∧
    hasStationaryAction (fun _ => 1/2) := by
  have hi : interior (fun _ => 1/2) :=
    ⟨fun _ => rfl,continuous_const,fun _ => ⟨by norm_num,by norm_num⟩⟩
  refine ⟨⟨fun _ => rfl,aemeasurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,
    symbol_one,hi,sufficient hi ?_⟩
  exact ⟨Polynomial.C (1/2),1,fun x => by simp⟩

end PriceOfLocality.Chain
