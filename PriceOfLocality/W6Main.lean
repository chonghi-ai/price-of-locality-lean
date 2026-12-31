import PriceOfLocality.W6Packet

/-! Lemma 4.2 on the infinite chain: the operator / occupation identities,
the sharp error for continuous symbols and the finite compression bounds. -/
noncomputable section
namespace PriceOfLocality.Chain
open Real Set MeasureTheory Filter AddCircle
variable {n p : ℝ → ℝ}

theorem momentum_cont (hn : symbol n) (hc : Continuous n) : Continuous (momentum n) :=
  liftIoc_continuous (hn.1 (-π)).symm hc.continuousOn

theorem chain_max (hn : symbol n) (hp : symbol p) (hc : Continuous n) (hd : Continuous p) :
    IsGreatest (range (fun x => |n x - p x|)) (chainError n p) := by
  let F (t : Momentum) := |momentum n t - momentum p t|
  have hF : Continuous F := ((momentum_cont hn hc).sub (momentum_cont hp hd)).abs
  have he : (fun t => max (F t) (chainError n p)) = (fun _ => chainError n p) := by
    apply (Continuous.ae_eq_iff_eq haar (hF.max continuous_const) continuous_const).mp
    filter_upwards [chainError_bound hn hp] with t ht
    exact max_eq_right ht
  have hb (t : Momentum) : F t ≤ chainError n p :=
    max_eq_right_iff.mp (congrFun he t)
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hF.continuousOn
  constructor
  · refine ⟨(equivIoc (2*π) (-π) u).val,?_⟩
    change F u = chainError n p
    exact le_antisymm (hb u) (chainError_le (Eventually.of_forall
      fun t => hu (mem_univ t)))
  · rintro _ ⟨x,rfl⟩
    simpa only [F,momentum_coe hn,momentum_coe hp] using hb (x:Momentum)

theorem chain_accuracy (hn : symbol n) (hp : symbol p) :
    ‖siteCov hn - siteCov hp‖ = chainError n p ∧
    sSup (packetErrors hn hp) = chainError n p ∧
    (Continuous n → Continuous p →
      IsGreatest (range (fun x => |n x - p x|)) (chainError n p)) ∧
    ∀ {k : ℕ} {x : Fin k → ℤ}, Function.Injective x → ∀ f : Fin k → ℂ,
      |(∑ i, ∑ j, star (f i)*f j*(four n (x j - x i)-four p (x j - x i))).re| ≤
        chainError n p * ∑ i, Complex.normSq (f i) := by
  obtain ⟨f,hf,_⟩ := packet_near hn hp one_pos
  exact ⟨site_error hn hp,(packet_lub hn hp).csSup_eq ⟨_,f,hf,rfl⟩,
    chain_max hn hp,fun hx g => quad_error hn hp hx g⟩

end PriceOfLocality.Chain
