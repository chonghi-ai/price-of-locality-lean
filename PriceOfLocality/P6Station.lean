import PriceOfLocality.FProduct

/-! Mode generators. Neither individual rate need be strictly positive. -/
noncomputable section
namespace PriceOfLocality.RingCAR
variable {N : ℕ}

def modeH (e : Fin N → ℝ) : Op N :=
  ∑ i, (e i : ℂ) • (star (ann i) * ann i)

def modeGen (e l g : Fin N → ℝ) (ρ : Op N) : Op N :=
  (-Complex.I) • (modeH e * ρ - ρ * modeH e) +
  ∑ i, ((l i : ℂ) • diss (ann i) ρ + (g i : ℂ) • diss (star (ann i)) ρ)

def occRate (l g : Fin N → ℝ) (i : Fin N) : ℝ := g i / (l i + g i)

theorem occRate_mem {l g : Fin N → ℝ} (hl : ∀ i, 0 ≤ l i) (hg : ∀ i, 0 ≤ g i)
    (hp : ∀ i, 0 < l i + g i) (i : Fin N) : occRate l g i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (hg i) (hp i).le, (div_le_one (hp i)).mpr (le_add_of_nonneg_left (hl i))⟩

theorem one_mode_cancel {n : Fin N → ℝ} {l g : ℝ} {i : Fin N}
    (h : l * n i = g * (1 - n i)) :
    (l : ℂ) • diss (ann i) (density n) + (g : ℂ) • diss (star (ann i)) (density n) = 0 := by
  have hc : (l:ℂ) * n i = g * (1 - (n i:ℂ)) := by exact_mod_cast h
  have hx : (l:ℂ) • (ann i * density n) = (g:ℂ) • (density n * ann i) := by
    have h1 := congrArg (fun A : Op N => (l:ℂ) • A) (block_shift n i)
    have h2 := congrArg (fun A : Op N => (g:ℂ) • A) (block_shift n i)
    simp only [smul_smul,hc] at h1 h2
    have hs := congrArg₂ (HAdd.hAdd) h1 h2
    rw [← add_smul,← add_smul,← hc] at hs
    rw [show (l:ℂ)*(1-n i) + l*n i = l by ring,hc,show (g:ℂ)*(1-n i) + g*n i = g by ring] at hs
    exact hs
  have hy := congrArg star hx
  simp only [star_smul,star_mul,density_star,Complex.star_def,Complex.conj_ofReal] at hy
  have hs := ann_star_anti i i
  rw [if_pos rfl] at hs
  have h0 := number_comm n i
  have h' : ann i * star (ann i) * density n = density n * (ann i * star (ann i)) := by
    rw [eq_sub_of_add_eq hs, sub_mul, mul_sub, one_mul,mul_one,h0]
  simp only [diss,star_star,h0,h',smul_sub,← smul_mul_assoc,hx,← hy]
  simp only [smul_mul_assoc,mul_assoc]
  module

theorem mode_stationary (e l g : Fin N → ℝ) (hp : ∀ i, 0 < l i + g i) :
    modeGen e l g (density (occRate l g)) = 0 := by
  have hc (n : Fin N → ℝ) : modeH e * density n = density n * modeH e := by
    simp only [modeH,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,number_comm]
  rw [modeGen,hc,sub_self,smul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro i _
  apply one_mode_cancel
  unfold occRate
  have hh := hp i
  field_simp
  ring

end PriceOfLocality.RingCAR
