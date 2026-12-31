import PriceOfLocality.Q6State
import PriceOfLocality.Q6Jets
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain Set
theorem con_deriv (C H : Mat k) (c : Bool) (i j : Fin k) (x : ℝ) :
    HasDerivAt (fun t => con (segment C H t) c i j) (slope H c i j) x := by
  have e : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x))
  have g (l r : Fin k) : HasDerivAt (fun t => segment C H t l r) (H l r) x := by
    simpa [segment] using (e.mul_const (H l r)).const_add (C l r)
  cases c
  · exact (g j i).const_sub _
  · exact g i j

theorem path_diff (C H : Mat k) (ρ : ℝ → Op k)
    (h : ∀ t ∈ Icc (0:ℝ) 1, gaussian (segment C H t) (ρ t))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (X : Op k) :
    HasDerivWithinAt (fun t => ev (ρ t) X) (ev (ρ x) (diff H X)) (Icc (0:ℝ) 1) x := by
  refine wick_induction (fun Y => HasDerivWithinAt (fun t => ev (ρ t) Y)
    (ev (ρ x) (diff H Y)) (Icc (0:ℝ) 1) x) ?_ ?_ ?_ ?_ X
  · have h1 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ev (ρ t) 1 = 1 := by
      rw [ev,mul_one,(h t ht).1.2.1]
    dsimp only
    rw [diff_one, show ev (ρ x) 0 = 0 by simp [ev]]
    exact ((hasDerivAt_const x (1:ℂ)).hasDerivWithinAt).congr h1 (h1 x hx)
  · intro A B ha hb
    simp only [diff_add,ev_add]
    exact ha.add hb
  · intro z A ha
    simp only [diff_smul,ev_smul]
    exact ha.const_mul z
  · intro c i A _ hd
    rw [diff_left,ev_add,ev_sum,(h x hx).2 c i (diff H A),← sum_add_distrib]
    simp only [ev_smul,← diff_comm]
    have derivs (j : Fin k) (_ : j ∈ Finset.univ) :=
      (con_deriv C H c i j x).hasDerivWithinAt.fun_mul (hd c j)
    exact (HasDerivWithinAt.fun_sum derivs).congr (fun t ht => (h t ht).2 c i A)
      ((h x hx).2 c i A)

theorem gaussian_unique {C : Mat k} {ρ σ : Op k} (hρ : gaussian C ρ) (hσ : gaussian C σ) :
    ρ = σ := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  refine wick_induction (fun Y => ev ρ Y = ev σ Y) ?_ ?_ ?_ ?_ X
  · dsimp only; rw [ev,ev,mul_one,mul_one,hρ.1.2.1,hσ.1.2.1]
  · intro A B ha hb; rw [ev_add,ev_add,ha,hb]
  · intro z A ha; rw [ev_smul,ev_smul,ha]
  · intro c i A _ hd
    rw [hρ.2,hσ.2]
    simp_rw [hd]

theorem gaussian_path {C D : Mat k} (hc : admissible C) (hd : admissible D) :
    ∃ ρ : ℝ → Op k, ∀ t ∈ Icc (0:ℝ) 1, gaussian (segment C (D-C) t) (ρ t) := by
  have e (t : ℝ) : ∃ ρ, t ∈ Icc (0:ℝ) 1 → gaussian (segment C (D-C) t) ρ := by
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨ρ,hρ⟩ := gaussian_exists (seg_admissible hc hd t ht)
      exact ⟨ρ,fun _ => hρ⟩
    exact ⟨0,fun h => (ht h).elim⟩
  exact Classical.axiomOfChoice e

end PriceOfLocality.Marginal
