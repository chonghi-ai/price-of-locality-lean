import PriceOfLocality.P6Spectrum

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

theorem centered_spectrum (e l g : Fin N → ℝ) (i : Fin N) :
    ∃ z : Code N, parityCode z = 1 ∧ spectrumValue e l g z = -((l i:ℂ) + g i) := by
  let z : Code N := fun j => if j = i then (true,true) else (false,false)
  refine ⟨z,prod_eq_one ?_,?_⟩
  · intro j _
    by_cases h : j = i <;> simp [z,h,bitSign]
  · rw [spectrumValue,sum_eq_single i]
    · simp [z,eigenTerm]
    · exact fun j _ hj => by simp [z,hj,eigenTerm]
    · simp

theorem even_bound (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i)
    (z : Code N) (hz : z ≠ emptyCode N) (hs : parityCode z = 1)
    (r : ℝ) (hmin : ∀ i, r ≤ l i + g i) : r ≤ -(spectrumValue e l g z).re := by
  rw [real_spectrum]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have h0 (j : Fin N) := decay_nonneg (hp j) (z j)
  by_cases h : (z i).1 = (z i).2
  · refine le_trans ?_ (single_le_sum (fun j _ => h0 j) (mem_univ i))
    have hb : (z i).1 = true := by
      unfold emptyCode at hi
      generalize z i = b at *
      rcases b with ⟨_|_,_|_⟩ <;> simp_all
    rw [decay,if_pos h,if_pos hb]
    exact hmin i
  have h2 : ∃ j, j ≠ i ∧ (z j).1 ≠ (z j).2 := by
    by_contra! hnone
    rw [parityCode,prod_eq_single i] at hs
    · norm_num [bitSign,h] at hs
    · exact fun j _ hj => by simp [bitSign,hnone j hj]
    · simp
  obtain ⟨j,hji,hj⟩ := h2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {j,i})
    (fun k _ _ => h0 k))
  rw [sum_pair hji]
  simp only [decay,if_neg h,if_neg hj]
  linarith [hmin i,hmin j]

def evenRates (e l g : Fin N → ℝ) : Set ℝ :=
  {r | ∃ w : ℂ, w ≠ 0 ∧ r = -w.re ∧ ∃ X : Op N, X ≠ 0 ∧ par X = X ∧
    adjModes e l g X = w • X}

theorem even_gap (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i) (i : Fin N)
    (hm : ∀ j, l i + g i ≤ l j + g j) : IsLeast (evenRates e l g) (l i + g i) := by
  constructor
  · obtain ⟨z,hz,hv⟩ := centered_spectrum e l g i
    refine ⟨_,?_,?_,modeVec (occRate l g) z,modeVec_ne_zero _ _,?_,mode_eigen e l g hp z⟩
    · rw [hv,neg_ne_zero,← Complex.ofReal_add]
      exact_mod_cast (hp i).ne'
    · simp [hv]
    · rw [mode_par,hz,one_smul]
  · rintro r ⟨w,hw,rfl,X,hX,hs,he⟩
    obtain ⟨z,hp',rfl⟩ := (spectrum_iff e l g hp 1 w).mp ⟨X,hX,by rwa [one_smul],he⟩
    apply even_bound e l g hp z _ hp' _ hm
    rintro rfl
    simp [spectrumValue,emptyCode,eigenTerm] at hw

theorem least_even_gap [NeZero N] (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i) :
    IsLeast (evenRates e l g) (univ.inf' univ_nonempty (fun j => l j + g j)) := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun j => l j + g j)
  rw [hi]
  apply even_gap e l g hp i
  intro j
  rw [← hi]
  exact inf'_le _ (mem_univ j)

end PriceOfLocality.RingCAR
