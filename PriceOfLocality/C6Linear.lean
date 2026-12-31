import PriceOfLocality.C6Witness
import PriceOfLocality.P6Translate

/-! Two homogeneous local jump types and their finite-ring realizations. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Fin.CommRing

variable {m : ℕ}

def annihilate (u : Fin (m+1) → ℂ) : Fam := ∑ j, u j • c j.val
def linearPair (u v : Fin (m+1) → ℂ) (b : Bool) : Fam :=
  if b then star (annihilate v) else annihilate u

theorem annihilate_local (u : Fin (m+1) → ℂ) : annihilate u ∈ locAlg (win m) :=
  loc_sum fun j _ => (locAlg _).smul_mem (c_win j) _

theorem pair_local (u v : Fin (m+1) → ℂ) (b : Bool) : linearPair u v b ∈ locAlg (win m) := by
  cases b
  · exact annihilate_local u
  · exact loc_star (annihilate_local v)

theorem annihilate_eval (u : Fin (m+1) → ℂ) (t : ℤ) (l : ℕ) :
    annihilate u t l = lin u (t:Fin (l+1)) := by
  simp only [annihilate,sum_apply,Pi.smul_apply,c_eval,Int.cast_natCast,lin]

theorem par_sum {N : ℕ} {ι : Type} (s : Finset ι) (f : ι → Op N) :
    par (∑ x ∈ s, f x) = ∑ x ∈ s, par (f x) := by simp only [par,mul_sum,sum_mul]

theorem annihilate_odd (u : Fin (m+1) → ℂ) : twist (annihilate u) = -annihilate u := by
  funext t l
  simp only [twist,annihilate_eval,Pi.neg_apply,lin,par_sum,par_smul,par_site,smul_neg,sum_neg_distrib]

theorem pair_odd (u v : Fin (m+1) → ℂ) (b : Bool) :
    twist (linearPair u v b) = -linearPair u v b := by
  cases b
  · exact annihilate_odd _
  · change twist (star (annihilate v)) = -star (annihilate v)
    have h : twist (star (annihilate v)) = star (twist (annihilate v)) :=
      funext fun _ => funext fun _ => par_star _
    rw [h,annihilate_odd,star_neg]

theorem scalar_odd_zero {X : Fam} (hs : Scalar X) (ho : twist X = -X) :
    Same X 0 := by
  obtain ⟨z,hz⟩ := hs
  filter_upwards [hz] with l hl
  intro t
  have e : par (X t l) = -X t l := congrFun (congrFun ho t) l
  have hp : par (X t l) = X t l := by rw [hl t];simp [par_smul,par_one]
  exact operator_neg_self (e.symm.trans hp)

theorem annihilate_nonscalar {u : Fin (m+1) → ℂ} (h : 0 < linRate u 0) :
    ¬ Scalar (annihilate u) := by
  intro hs
  obtain ⟨l,hl⟩ := (scalar_odd_zero hs (annihilate_odd u)).exists
  let A : Fin (l+1) → Op (l+1) := fun i => ampl u (angle i) • ann i
  have he (x : Fin (l+1)) : site A x = 0 := by
    have e := hl x.val
    rw [annihilate_eval,Int.cast_natCast,Fin.cast_val_eq_self,lin_fourier] at e
    exact e
  have hz : A 0 = 0 := by rw [← forward A];simp [he]
  have ha : ann (0:Fin (l+1)) ≠ 0 := by
    intro e
    simpa [e] using ann_star_anti (0:Fin (l+1)) 0
  have hu : ampl u 0 ≠ 0 := by
    intro e
    simp [linRate,e] at h
  have hw : angle (0:Fin (l+1)) = 0 := by simp [angle]
  exact (smul_ne_zero hu ha) (by simpa only [A,hw] using hz)

theorem pair_nonscalar {u v : Fin (m+1) → ℂ} (hu : ∀ x, 0 < linRate u x)
    (hv : ∀ x, 0 < linRate v x) (b : Bool) : ¬ Scalar (linearPair u v b) := by
  cases b
  · exact annihilate_nonscalar (hu _)
  · rintro ⟨z,hz⟩
    apply annihilate_nonscalar (hv _)
    refine ⟨star z,?_⟩
    filter_upwards [hz] with l hl
    intro t
    simpa only [linearPair,↓reduceIte,Pi.star_apply,star_star,Pi.smul_apply,
      Pi.one_apply,star_smul,star_one] using congrArg star (hl t)

end PriceOfLocality.Chain
