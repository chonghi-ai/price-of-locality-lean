import PriceOfLocality.ERing
import PriceOfLocality.FLocalExample

/-! R4-L in the exact model of Theorem 3.8. The scalar family is stationary.
A site annihilator lies in the same local algebra and acts nontrivially. -/
noncomputable section
namespace PriceOfLocality.RingCAR
variable {N m : ℕ}

theorem unit_diss (ρ : Op N) : diss 1 ρ = 0 := by
  rw [diss,star_one,one_mul,mul_one,one_mul,one_mul,mul_one,← two_smul ℂ,
    smul_smul,div_mul_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0),one_smul,sub_self]

theorem unit_stationary (ρ : Op N) : total 0 (fun _ : Unit => 1) ρ = 0 := by
  simp [total, unit_diss]

variable [NeZero N]

theorem ring_witness (hN : 4*m+2 ≤ N) {β : ℝ} (hb : 0 < β) (x : Fin N) :
    star (0 : Op N) = 0 ∧ (1 : Op N) ∈ arcAlg m x ∧
    total 0 (fun _ : Unit => 1) (gibbs β (ham N)) = 0 ∧
    site ann x ∈ arcAlg m x ∧
    (¬ ∃ z : ℂ, site ann x = z • (1 : Op N)) ∧
    adjD (site ann x) (star (site ann x) * site ann x) ≠ 0 ∧
    ∀ H' : Op N, star H' = H' →
      total H' (fun _ : Unit => site ann x) (gibbs β (ham N)) ≠ 0 := by
  refine ⟨star_zero _,(arcAlg m x).one_mem,unit_stationary _,site_local m x,
    site_not_scalar x,(site_dissipates x).2,?_⟩
  intro H' hH h
  exact site_not_scalar x (finite_ring_no_go hN hb H' hH (fun _ : Unit => site ann x)
    (fun _ => ⟨x,site_local m x⟩) h ())

theorem boundary_witnesses (β : ℝ) (hb : 0 < β) :
    (site ann (0 : Fin 2) ∈ arcAlg 0 0 ∧
      total 0 (fun _ : Unit => site ann (0 : Fin 2)) (gibbs β (ham 2)) ≠ 0) ∧
    (site ann (5 : Fin 6) ∈ arcAlg 1 5 ∧
      total 0 (fun _ : Unit => site ann (5 : Fin 6)) (gibbs β (ham 6)) ≠ 0) := by
  have h₂ := ring_witness (m:=0) (by decide) hb (0 : Fin 2)
  have h₆ := ring_witness (m:=1) (by decide) hb (5 : Fin 6)
  exact ⟨⟨h₂.2.2.2.1,h₂.2.2.2.2.2.2 0 (star_zero _)⟩,
    ⟨h₆.2.2.2.1,h₆.2.2.2.2.2.2 0 (star_zero _)⟩⟩

end PriceOfLocality.RingCAR
