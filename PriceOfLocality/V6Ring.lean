import PriceOfLocality.V6Necessary
import PriceOfLocality.V6Two

/-! Proposition 3.9, including equality. Two species of translated
two-site jumps suffice. The constructed Hermitian correction is zero. -/
noncomputable section
namespace PriceOfLocality.Five
open Real RingCAR

theorem realizes_balance {β : ℝ} (l g' : Fin (1+1) → ℂ)
    (hp : ∀ x : ℝ, 0 < linRate g' x)
    (hb : ∀ i : Fin 5, linRate l (angle i) =
      exp (2*β*cos (angle i)) * linRate g' (angle i)) : Realizable β := by
  let u : Unit → Fin (1+1) → ℂ := fun _ => l
  let v : Unit → Fin (1+1) → ℂ := fun _ => g'
  let e : Fin 5 → ℝ := fun _ => 0
  have hu (t : ℝ) : sumRate u t = linRate l t := by simp [sumRate,u]
  have hv (t : ℝ) : sumRate v t = linRate g' t := by simp [sumRate,v]
  have hn (i : Fin 5) : 0 < sumRate u (angle i) + sumRate v (angle i) := by
    rw [hu,hv,hb]
    exact add_pos (mul_pos (exp_pos _) (hp _)) (hp _)
  have he : occRate (sumRate u ∘ angle) (sumRate v ∘ angle) = (fermi β : Fin 5 → ℝ) := by
    funext i
    simp only [occRate,Function.comp_apply,hu,hv,hb,fermi]
    have hi := hp (angle i)
    rw [← add_one_mul]
    field_simp
    ring
  refine ⟨(Unit × Fin 5) ⊕ (Unit × Fin 5), inferInstance,modeH e,translates u v,
    ?_,translates_local u v,?_,Sum.inl ((),0),?_⟩
  · simp [modeH,e]
  · rw [gibbs_eq,← he]
    exact translated_stationary u v e hn
  · have h0 := hb 0
    have hz : angle (0:Fin 5) = 0 := by simp [angle]
    rw [hz] at h0
    exact lin_nonscalar (show 0 < linRate l 0 by rw [h0]; exact mul_pos (exp_pos _) (hp _))

theorem sufficient {β : ℝ} (hb : 0 < β) (hle : β ≤ beta5) : Realizable β := by
  have hφ := (phi_nonpos_iff hb).mpr hle
  obtain ⟨p,q,hp,hq,h⟩ := affine_sufficient hb hφ
  obtain ⟨l,hl⟩ := ramp_realized (neg_nonneg.mpr hφ) (psi_pos hb).le
  obtain ⟨v,hv⟩ := ramp_realized hp.le hq.le
  apply realizes_balance l v
  · intro x
    rw [hv]
    exact ramp_positive hp hq (cos_mem_Icc x)
  · intro i
    rw [hl,hv]
    exact h _ (nodes_iff.mpr ⟨i,rfl⟩)

theorem five_site :
    (∃! β : ℝ, 0 < β ∧ phi β = 0) ∧ 0 < beta5 ∧ phi beta5 = 0 ∧
    ∀ β : ℝ, 0 < β → (Realizable β ↔ β ≤ beta5) :=
  ⟨positive_root_unique,beta5_pos,phi_zero,fun _ hb => ⟨necessary hb,sufficient hb⟩⟩

theorem threshold_witness :
    Realizable (beta5/2) ∧ Realizable beta5 ∧ ¬Realizable (2*beta5) ∧
      phi (beta5/2) < 0 ∧ 0 < phi (2*beta5) := by
  have hp := beta5_pos
  exact ⟨sufficient (half_pos hp) (half_lt_self hp).le,sufficient hp le_rfl,
    fun h => (show beta5 < 2*beta5 by linarith).not_ge (necessary (by positivity) h),
    phi_neg (half_pos hp) (half_lt_self hp),phi_pos (by linarith)⟩

end PriceOfLocality.Five
