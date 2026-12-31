import PriceOfLocality.P6Parity

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

theorem spectrum_iff (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i) (s w : ℂ) :
    (∃ X : Op N, X ≠ 0 ∧ par X = s • X ∧ adjModes e l g X = w • X) ↔
    ∃ z : Code N, parityCode z = s ∧ spectrumValue e l g z = w := by
  let n := occRate l g
  constructor
  · rintro ⟨X,hX,hpX,haX⟩
    have h : ∃ z, coord n z X ≠ 0 := by
      by_contra! h
      exact hX (by simpa [h] using (mode_expansion n X).symm)
    obtain ⟨z,hz⟩ := h
    have hx := diagonal_adj e l g hp (fun y => coord n y X)
    have hy := diagonal_par n (fun y => coord n y X)
    change adjModes e l g (∑ y, coord n y X • modeVec n y) =
      ∑ y, _ • modeVec n y at hx
    rw [mode_expansion,haX] at hx
    rw [mode_expansion,hpX] at hy
    apply_fun coord n z at hx hy
    rw [coord_smul,coord_diag,mul_comm] at hx hy
    exact ⟨z,mul_left_cancel₀ hz hy.symm,mul_left_cancel₀ hz hx.symm⟩
  · rintro ⟨z,rfl,rfl⟩
    exact ⟨modeVec n z, modeVec_ne_zero n z,mode_par n z, mode_eigen e l g hp z⟩

theorem parity_count (z : Code N) :
    parityCode z = (-1:ℂ) ^ (univ.filter (fun i => (z i).1 ≠ (z i).2)).card := by
  rw [← prod_const,prod_filter]
  simp [parityCode,bitSign,ite_not]

def decay (r : ℝ) (b : Bool × Bool) :=
  if b.1 = b.2 then (if b.1 then r else 0) else r/2

theorem real_spectrum (e l g : Fin N → ℝ) (z : Code N) :
    -(spectrumValue e l g z).re = ∑ i, decay (l i + g i) (z i) := by
  rw [spectrumValue,Complex.re_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  generalize z i = b
  rcases b with ⟨_|_,_|_⟩ <;> simp [decay,eigenTerm] <;> ring

theorem decay_nonneg {r : ℝ} (hr : 0 < r) (b : Bool × Bool) : 0 ≤ decay r b := by
  unfold decay
  split_ifs <;> linarith

theorem strict_spectrum (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i)
    (z : Code N) (hz : z ≠ emptyCode N) : 0 < -(spectrumValue e l g z).re := by
  rw [real_spectrum]
  apply sum_pos' (fun i _ => decay_nonneg (hp i) _)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  refine ⟨i,mem_univ _,?_⟩
  have hr := hp i
  unfold emptyCode at hi
  generalize z i = b at *
  rcases b with ⟨_|_,_|_⟩ <;> simp [decay] at * <;> linarith

theorem mode_unique (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i)
    (ρ : Op N) (ht : Matrix.trace ρ = 1) (hs : modeGen e l g ρ = 0) :
    ρ = density (occRate l g) := by
  let n := occRate l g
  have vanish (z : Code N) (hz : z ≠ emptyCode N) (σ : Op N) (hσ : modeGen e l g σ = 0) :
      ev σ (modeVec n z) = 0 := by
    have h := modes_dual e l g σ (modeVec (occRate l g) z)
    rw [hσ,zero_mul,Matrix.trace_zero,mode_eigen e l g hp,ev_smul] at h
    refine (mul_eq_zero.mp h.symm).resolve_left ?_
    intro he
    have := strict_spectrum e l g hp z hz
    simp [he] at this
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  change ev ρ X = ev (density n) X
  rw [← mode_expansion n X,ev_sum,ev_sum]
  apply sum_congr rfl
  intro z _
  rw [ev_smul,ev_smul]
  by_cases h : z = emptyCode N
  · rw [h,modeVec_empty,ev,ev,mul_one,mul_one,ht,trace_density]
  rw [vanish z h ρ hs,vanish z h _ (mode_stationary _ _ _ hp)]

end PriceOfLocality.RingCAR
