import PriceOfLocality.C6NoGo

/-! Nonempty and nondegenerate chain tests, including an original mixed jump. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real Filter

theorem averaged_zero_H {K : Cov} (hk : available K) (A : Fam) : averaged false K 0 A = 0 := by
  have h (x : ℤ) : ActionOp false (tau x 0) A = 0 := by
    have h0 : tau x 0 = 0 := rfl
    rw [h0]
    simp [ActionOp,C]
  simp [averaged,h,omega_zero hk]

theorem stationary_scalar {ι : Type} [Fintype ι] {n : ℝ → ℝ} (hn : symbol n) (z : ι → ℂ) :
    stationaryEven n 0 (fun i => z i • (1:Fam)) := by
  intro A ha _
  have hz (i : ι) : averaged true (dataK n) (z i • (1:Fam)) A = 0 :=
    averaged_scalar (symbol_available hn) (localAlg.smul_mem localAlg.one_mem (z i))
      ⟨z i,Eventually.of_forall fun _ _ => rfl⟩ ha
  simp [action,hz,averaged_zero_H (symbol_available hn)]

theorem zero_density_legal : (0:Fam) ∈ localAlg ∧ EvenObs 0 ∧ Same (star (0:Fam)) 0 := by
  refine ⟨localAlg.zero_mem,Eventually.of_forall fun _ _ => ?_,?_⟩
  · simp [twist,par]
  · rw [star_zero]
    exact Eventually.of_forall fun _ _ => rfl

def mixedJump := c 0 + 1

theorem mixed_local : mixedJump ∈ locAlg (win 0) :=
  (locAlg _).add_mem (gen_mem (by change (0:ℤ) ∈ win 0; simp [win])) (locAlg _).one_mem

theorem mixed_parity : ¬ EvenObs mixedJump ∧ ¬ Same (twist mixedJump) (-mixedJump) := by
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h.exists
    have hu := hl 0
    simp only [twist,mixedJump,Pi.add_apply,Pi.one_apply,c_eval,par_add,par_one,
      add_left_inj] at hu
    exact site_not_even _ hu
  · intro h
    obtain ⟨l,hl⟩ := h.exists
    have hu := hl 0
    simp only [twist,mixedJump,Pi.add_apply,Pi.one_apply,Pi.neg_apply,c_eval,par_add,par_one,
      par_site,neg_add,add_right_inj] at hu
    exact one_ne_zero (operator_neg_self hu.symm)

theorem mixed_not_scalar : ¬ Scalar mixedJump := by
  rintro ⟨z,hz⟩
  apply mixed_parity.1
  filter_upwards [hz] with l hl
  intro t
  rw [twist,hl t]
  simp [par_smul,par_one]

theorem cos_trig : Trig 1 Real.cos := by simpa using Trig.cos 1 (le_refl 1)

theorem cos_nonconst : ¬ ∃ c, ∀ x, Real.cos x = c := by
  rintro ⟨c,h⟩
  have he := (h 0).trans (h π).symm
  norm_num at he

theorem thermal_witness (β : ℝ) (hb : 0 < β) :
    interior (thermalOcc β Real.cos) ∧
    stationaryEven (thermalOcc β Real.cos) 0 (fun _ : Unit => (1:Fam)) ∧
    ¬ stationary₂ (thermalOcc β Real.cos) 0 (fun _ : Unit => mixedJump) := by
  have hn := thermal_interior cos_trig β
  refine ⟨hn,?_,?_⟩
  · simpa only [one_smul] using stationary_scalar hn.symb (fun _ : Unit => (1:ℂ))
  · exact fun hs => mixed_not_scalar
      (all_scalar cos_trig cos_nonconst hb localAlg.zero_mem (fun _ => loc_le _ mixed_local) hs ())

end PriceOfLocality.Chain
