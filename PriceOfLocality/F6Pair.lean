import PriceOfLocality.F6Fejer

/-! A single loss and a single gain amplitude, on the same window.
The creation operator is the adjoint of the gain-side annihilator,
so its coefficients in the negative-phase convention are conjugated. -/
noncomputable section
namespace PriceOfLocality.RingCAR
variable {m : ℕ} {g l : ℝ → ℝ} {N : ℕ} [NeZero N]

def singleJumps (v u : Fin (m+1) → ℂ) :
    (Unit × Fin N) ⊕ (Unit × Fin N) → Op N :=
  translates (fun _ => u) (fun _ => v)

theorem single_local (v u : Fin (m+1) → ℂ) (x : Fin N) :
    singleJumps v u (.inl ((),x)) ∈ arcAlg m x ∧
    singleJumps v u (.inr ((),x)) ∈ arcAlg m x :=
  ⟨(lin_local u x).1,(lin_local v x).2⟩

theorem single_modes (v u : Fin (m+1) → ℂ) (e : Fin N → ℝ) (ρ : Op N) :
    total (modeH e) (singleJumps v u) ρ =
      modeGen e (linRate u ∘ angle) (linRate v ∘ angle) ρ := by
  rw [singleJumps,translated_modes]
  have h (w : Fin (m+1) → ℂ) : sumRate (fun _ : Unit => w) = linRate w := by
    funext t
    simp [sumRate]
  rw [h,h]

theorem single_stationary (v u : Fin (m+1) → ℂ) (e : Fin N → ℝ)
    (hp : ∀ t, 0 < linRate v t + linRate u t) :
    total (modeH e) (singleJumps v u)
      (density (occRate (linRate u ∘ angle) (linRate v ∘ angle))) = 0 := by
  rw [single_modes]
  exact mode_stationary _ _ _ (fun i => by simpa only [Function.comp_apply,add_comm] using hp (angle i))

theorem single_realization (hg : Trig m g) (hl : Trig m l)
    (hg' : ∀ t, 0 ≤ g t) (hl' : ∀ t, 0 ≤ l t) :
    ∃ v u : Fin (m+1) → ℂ, linRate v = g ∧ linRate u = l ∧
      ∀ {N : ℕ} [NeZero N] (e : Fin N → ℝ) (ρ : Op N),
        total (modeH e) (singleJumps v u) ρ =
          modeGen e (l ∘ angle) (g ∘ angle) ρ := by
  obtain ⟨v,hv⟩ := fejer_riesz hg hg'
  obtain ⟨u,hu⟩ := fejer_riesz hl hl'
  refine ⟨v,u,funext hv,funext hu,?_⟩
  intro n _ e ρ
  rw [single_modes,funext hv,funext hu]

theorem test_factors (m : ℕ) (hm : 1 ≤ m) :
    ∃ z p q s : Fin (m+1) → ℂ,
      (∀ x, linRate z x = 0) ∧ (∀ x, linRate p x = 1+Real.cos x) ∧
      (∀ x, linRate q x = 1-Real.cos x) ∧ (∀ x, linRate s x = 1+Real.sin x) := by
  have ho : Trig m (fun _ => 1) := by simpa using Trig.cos 0 (Nat.zero_le m)
  have hz : Trig m (fun _ => 0) := by simpa using Trig.sin 0 (Nat.zero_le m)
  have hc : Trig m Real.cos := by simpa using Trig.cos 1 hm
  have hs : Trig m Real.sin := by simpa using Trig.sin 1 hm
  have hq : Trig m (fun x => 1-Real.cos x) := by
    simpa only [neg_one_mul,sub_eq_add_neg] using ho.add (hc.scale (-1))
  obtain ⟨z,hz'⟩ := fejer_riesz hz (fun _ => le_rfl)
  obtain ⟨p,hp⟩ := fejer_riesz (ho.add hc) (fun x => by linarith [Real.neg_one_le_cos x])
  obtain ⟨q,hq'⟩ := fejer_riesz hq (fun x => sub_nonneg.mpr (Real.cos_le_one x))
  obtain ⟨s,hs'⟩ := fejer_riesz (ho.add hs) (fun x => by linarith [Real.neg_one_le_sin x])
  exact ⟨z,p,q,s,hz',hp,hq',hs'⟩

end PriceOfLocality.RingCAR
