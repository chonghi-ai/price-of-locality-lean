import PriceOfLocality.Q6Packet

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain

theorem one_site (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ∃ (ρ σ : Op 1) (h : (ρ-σ).IsHermitian),
      gaussian (allCov (fun _ : Fin 1 => a)) ρ ∧ gaussian (allCov (fun _ : Fin 1 => b)) σ ∧
      traceNorm h = 2*|a-b| := by
  let u (_ : Fin 1) := a
  let v (_ : Fin 1) := b
  have hc : admissible (allCov u) := ring_valid (fun _ => ha) labels_inj
  have hd : admissible (allCov v) := ring_valid (fun _ => hb) labels_inj
  obtain ⟨ρ,hρ⟩ := gaussian_exists hc
  obtain ⟨σ,hσ⟩ := gaussian_exists hd
  obtain ⟨h1,h2⟩ := marginal_bounds hd hc hσ hρ
  obtain ⟨h,hv⟩ := (ring_accuracy u v).1
  have e : ringError u v = |a-b| := by
    obtain ⟨j,hj⟩ := (ring_worst u v).1
    exact hj.symm
  have hh := trace_dim h
  rw [Fintype.card_fin,Nat.cast_one,one_mul,hv,e] at hh
  rw [hv,e] at h1
  exact ⟨ρ,σ,_,hρ,hσ,le_antisymm (h2.trans (mul_le_mul_of_nonneg_left hh (by norm_num))) h1⟩

theorem one_site_endpoints :
    (∃ (ρ σ : Op 1) (h : (ρ-σ).IsHermitian), valid ρ ∧ valid σ ∧ traceNorm h = 2) ∧
    (∃ (ρ : Op 1) (h : (ρ-ρ).IsHermitian), valid ρ ∧ traceNorm h = 0) := by
  constructor
  · obtain ⟨ρ,σ,h,hρ,hσ,he⟩ := one_site 1 0 (by simp) (by simp)
    exact ⟨ρ,σ,h,hρ.1,hσ.1,by simpa using he⟩
  · obtain ⟨ρ,σ,h,hρ,hσ,he⟩ := one_site 0 0 (by simp) (by simp)
    obtain rfl := gaussian_unique hρ hσ
    exact ⟨ρ,h,hρ.1,by simpa using he⟩

theorem empty_restriction {K : Cov} {x : Fin 0 → ℤ} (hc : admissible (restrictC K x)) :
    ∃ ρ, gaussian (restrictC K x) ρ ∧ traceNorm hc.1 = 0 ∧ opNorm hc.1 = 0 := by
  obtain ⟨ρ,hρ⟩ := gaussian_exists hc
  refine ⟨ρ,hρ,by simp [traceNorm],?_⟩
  simp [opNorm]

end PriceOfLocality.Marginal
