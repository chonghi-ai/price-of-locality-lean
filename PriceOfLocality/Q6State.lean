import PriceOfLocality.Q6Cov

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain

theorem gaussian_exists {C : Mat k} (h : admissible C) : ∃ ρ, gaussian C ρ := by
  let U := h.1.eigenvectorUnitary
  let n := h.1.eigenvalues
  have hn (j : Fin k) : n j ∈ Set.Icc (0:ℝ) 1 := by
    have q := h.2 (fun i => h.1.eigenvectorUnitary.val i j)
    rw [col_size,form_eigen] at q
    exact q
  obtain ⟨ρ,hρ,hh⟩ := prepare U n hn univ
  refine ⟨ρ,hρ,?_⟩
  intro c i X
  have shiftR (r : Fin k) : ev ρ (rotMode U c r * X) =
      occU n c r * ev ρ (RingCAR.deriv (rotMode U c r) X) := by
    cases c
    · exact shift_ev hρ (rot_car U r).1 (hh r (mem_univ _)) X
    · simpa only [rotMode,occU,ite_true,Complex.ofReal_sub,Complex.ofReal_one,
        sub_sub_cancel] using shift_ev hρ (rot_car U r).starred.1
        (shift_star hρ (hh r (mem_univ _))) X
  rw [mode_expand U c i, Finset.sum_mul,ev_sum]
  simp only [Matrix.smul_mul,ev_smul,shiftR,deriv_sum,ev_sum,Finset.mul_sum]
  simp only [con_expansion h.1,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun r _ => by dsimp [U,n]; ring

def segment (C H : Mat k) (t : ℝ) := C + (t:ℂ) • H

theorem seg_admissible {C D : Mat k} (hc : admissible C) (hd : admissible D)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : admissible (segment C (D-C) t) := by
  constructor
  · unfold segment IsHermitian
    rw [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hc.1.eq,
      (hd.1.sub hc.1).eq]
  intro u
  have eq : form (segment C (D-C) t) u = (1-t)*form C u + t*form D u := by
    unfold form
    have er (s : ℝ) (z : ℂ) : s * z.re = ((s:ℂ)*z).re := by simp
    rw [er,er (s := t),← Complex.add_re]
    congr 1
    simp only [segment,add_apply,smul_apply,smul_eq_mul,sub_apply,Finset.mul_sum,
      ← sum_add_distrib,Complex.ofReal_sub,Complex.ofReal_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact convex_Icc (0:ℝ) (size u) (hc.2 u) (hd.2 u) (sub_nonneg.mpr ht.2) ht.1 (by ring)

theorem gaussian_cov {ρ : Op k} {C : Mat k} (h : gaussian C ρ) (i j : Fin k) :
    ev ρ (star (ann i) * ann j) = C i j := by
  rw [show star (ann i) = mode true i from rfl,h.2]
  have he (l : Fin k) : RingCAR.deriv (mode true l) (ann j) =
      if l = j then 1 else 0 := by
    rw [RingCAR.deriv, par_ann,neg_mul,sub_neg_eq_add,add_comm]
    simpa [mode,eq_comm] using ann_star_anti j l
  rw [sum_eq_single j]
  · rw [he,if_pos rfl,ev,mul_one,h.1.2.1,mul_one,con,if_pos rfl]
  · intro l _ hl; rw [he,if_neg hl,ev,mul_zero,trace_zero,mul_zero]
  simp


end PriceOfLocality.Marginal
