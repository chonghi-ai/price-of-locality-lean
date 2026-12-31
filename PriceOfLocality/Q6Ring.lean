import PriceOfLocality.Q6Form

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain Fin.CommRing
variable {N : ℕ} [NeZero N] {n p : Fin N → ℝ} {x : Fin k → ℤ}

def siteRows (N : ℕ) [NeZero N] (x : Fin k → ℤ) (r : Fin N) (i : Fin k) :=
  coeff r (x i : Fin N)

theorem ring_expansion (x : Fin k → ℤ) (n : Fin N → ℝ) (i j : Fin k) :
    restrictC (ringCov n) x i j =
      ∑ r, (n r:ℂ) * star (siteRows N x r i) * siteRows N x r j := by
  simp only [restrictC,of_apply,ringCov,siteRows,fMom,Finset.mul_sum,mul_assoc,coeff_site_pair]
  exact sum_congr rfl fun _ _ => by ring

theorem ring_size (hx : Function.Injective (fun i => (x i : Fin N))) (u : Fin k → ℂ) :
    size (analysisVec (siteRows N x) u) = size u := by
  refine size_sum _ _ (fun i j => ?_)
  simp_rw [siteRows,coeff_swap _ (x i:Fin N),coeff_swap _ (x j:Fin N),coeff_ortho]
  simp only [hx.eq_iff]

theorem ring_form (n : Fin N → ℝ) (x : Fin k → ℤ) (u : Fin k → ℂ) :
    form (restrictC (ringCov n) x) u =
      ∑ r, n r * Complex.normSq (analysisVec (siteRows N x) u r) :=
  form_sum _ _ _ _ (ring_expansion x n)

theorem ring_valid (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    (hx : Function.Injective (fun i => (x i : Fin N))) : admissible (restrictC (ringCov n) x) := by
  constructor
  · ext i j
    simp only [conjTranspose_apply,restrictC,of_apply,ringCov,mom_star,neg_sub]
  intro u
  rw [ring_form]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hn i).1 (Complex.normSq_nonneg _)
  · conv_rhs => rw [← ring_size hx u]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (Complex.normSq_nonneg _) (hn i).2

theorem ring_reduction (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    (hx : Function.Injective (fun i => (x i : Fin N))) :
    ∃ ρ, gaussian (restrictC (ringCov n) x) ρ ∧
      ∀ w : List (Letter k), ev ρ (localWord w) =
        ev (density n) (word 0 (w.map (label x))) := by
  have hh : distinct (ringCov n) x := by
    intro i j
    simp only [ringCov,mom_one_pair,hx.eq_iff,eq_comm]
  obtain ⟨ρ,hρ,h⟩ := restrict_exists hh (ring_valid hn hx)
  exact ⟨ρ,hρ,fun w => by rw [h,wick_finite n 0 w.length _ (by simp)]⟩

def ringError (n p : Fin N → ℝ) :=
  Finset.univ.sup' univ_nonempty (fun i => |n i - p i|)

theorem ring_worst (n p : Fin N → ℝ) :
    IsGreatest (Set.range (fun i => |n i-p i|)) (ringError n p) := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => |n i - p i|)
  refine ⟨⟨i,hi.symm⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact le_sup' (fun i => |n i-p i|) (mem_univ j)

theorem ring_quad (n p : Fin N → ℝ) (hx : Function.Injective (fun i => (x i : Fin N)))
    (u : Fin k → ℂ) :
    |form (restrictC (ringCov n) x - restrictC (ringCov p) x) u| ≤ ringError n p * size u := by
  rw [form_sub,ring_form,ring_form,← sum_sub_distrib]
  simp_rw [← sub_mul]
  have he := weighted_bound (fun r => n r - p r) (analysisVec (siteRows N x) u)
    (fun r => (ring_worst n p).2 ⟨r,rfl⟩)
  rwa [ring_size hx] at he

theorem ring_marginals (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hx : Function.Injective (fun i => (x i : Fin N))) :
    ∃ ρ σ, gaussian (restrictC (ringCov n) x) ρ ∧ gaussian (restrictC (ringCov p) x) σ ∧
    (∀ w : List (Letter k), ev ρ (localWord w) = ev (density n) (word 0 (w.map (label x)))) ∧
    (∀ w : List (Letter k), ev σ (localWord w) = ev (density p) (word 0 (w.map (label x)))) ∧
    accuracy (restrictC (ringCov p) x) (restrictC (ringCov n) x) σ ρ (ringError n p) := by
  obtain ⟨ρ,hρ,hr⟩ := ring_reduction hn hx
  obtain ⟨σ,hσ,hs⟩ := ring_reduction hp hx
  exact ⟨ρ,σ,hρ,hσ,hr,hs,_,_,marginal_accuracy (ring_valid hp hx) (ring_valid hn hx) hσ hρ
    ((abs_nonneg _).trans ((ring_worst n p).2 ⟨0,rfl⟩)) (ring_quad n p hx)⟩

end PriceOfLocality.Marginal
