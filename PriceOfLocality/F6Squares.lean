import PriceOfLocality.F6Roots

/-! A polynomial with real nonnegative values on ℝ is a single complex
norm square there. The degree bound includes the constant and zero cases. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial ComplexConjugate Filter Topology Set

def rootPair (z : ℂ) := (X-C z)*(X-C (conj z))

theorem mirror_pair (z : ℂ) : mirror (rootPair z) = rootPair z := by
  simp [rootPair,mirror_mul,mirror_linear,mul_comm]

theorem rootPair_ne (z : ℂ) : rootPair z ≠ 0 :=
  mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)

theorem rootPair_eval (z : ℂ) (q : ℂ[X]) (x : ℝ) :
    ((rootPair z*q).eval (x:ℂ)).re = Complex.normSq ((x:ℂ)-z)*(q.eval (x:ℂ)).re := by
  have h : (rootPair z).eval (x:ℂ) = (Complex.normSq ((x:ℂ)-z):ℂ) := by
    rw [rootPair,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,
      ← Complex.mul_conj,map_sub,Complex.conj_ofReal]
  simp [h,Complex.mul_re]

theorem after_pair {z : ℂ} {q : ℂ[X]}
    (hn : ∀ x : ℝ, 0 ≤ ((rootPair z*q).eval (x:ℂ)).re) :
    ∀ x : ℝ, 0 ≤ (q.eval (x:ℂ)).re := by
  have h (x : ℝ) (hx : x ≠ z.re) : 0 ≤ (q.eval (x:ℂ)).re := by
    have hn' := hn x
    rw [rootPair_eval] at hn'
    apply nonneg_of_mul_nonneg_right hn'
    exact Complex.normSq_pos.mpr (sub_ne_zero.mpr fun he => hx (congrArg Complex.re he))
  intro x
  by_cases hx : x = z.re
  · subst x
    apply ge_of_tendsto (eval_re_limit q z.re (Ioi z.re))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t (ne_of_gt ht)
  · exact h x hx

theorem nonnegative_square {m : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ 2*m)
    (he : mirror p = p) (hn : ∀ x : ℝ, 0 ≤ (p.eval (x:ℂ)).re) :
    ∃ q : ℂ[X], q.natDegree ≤ m ∧
      ∀ x : ℝ, Complex.normSq (q.eval (x:ℂ)) = (p.eval (x:ℂ)).re := by
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases h : p.natDegree = 0
    · have hc := eq_C_of_natDegree_eq_zero h
      have hz := hn 0
      rw [hc,eval_C] at hz
      refine ⟨C (Real.sqrt (p.coeff 0).re:ℂ),by simp, fun t => ?_⟩
      rw [eval_C,Complex.normSq_ofReal,Real.mul_self_sqrt hz]
      exact congrArg Complex.re ((eval_C (x := (t:ℂ))).symm.trans
        (congrArg (fun g : ℂ[X] => g.eval (t:ℂ)) hc.symm))
    have hp := Nat.pos_of_ne_zero h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p (natDegree_pos_iff_degree_pos.mp hp).ne'
    obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hz
    have hpair : r.IsRoot (conj z) :=
      paired_root (hr ▸ he) (hr ▸ hn)
    obtain ⟨s,hs⟩ := dvd_iff_isRoot.mpr hpair
    have hps : p = rootPair z*s := by rw [hr,hs,rootPair,mul_assoc]
    have hsn : s ≠ 0 := by
      intro hs'
      exact ne_zero_of_natDegree_gt hp (by rw [hps,hs',mul_zero])
    rw [hps] at hd he hn ⊢
    rw [natDegree_mul (rootPair_ne _) hsn, rootPair, natDegree_mul
      (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C] at hd
    obtain ⟨q,hq,heq⟩ := ih (m-1) (by omega) (p := s) (by omega)
      (mirror_cancel (mirror_pair _) (rootPair_ne _) he) (after_pair hn)
    refine ⟨(X-C z)*q,natDegree_mul_le.trans ?_, fun x => ?_⟩
    · rw [natDegree_X_sub_C]
      omega
    · rw [eval_mul,eval_sub,eval_X,eval_C,map_mul,heq,rootPair_eval]

end PriceOfLocality.RingCAR
