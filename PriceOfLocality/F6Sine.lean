import PriceOfLocality.F6Endpoints

/-! Two explicit two-site amplitudes with sine terms. On the four-site
ring each side vanishes at one momentum, whereas the even gap is four. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Real Finset
open Complex (I)
open scoped ComplexOrder

def sineAmplitude (a : ℝ) : Fin (1+1) → ℂ := ![1,(a:ℂ)*I]

theorem sine_rate {a : ℝ} (ha : a^2 = 1) (t : ℝ) :
    linRate (sineAmplitude a) t = 2 - 2*a*sin t := by
  have he : ampl (sineAmplitude a) t = 1+(a:ℂ)*(I*wave t) := by
    simp [ampl,Fin.sum_univ_two,sineAmplitude,wave,mul_assoc]
  have hw : Complex.normSq (wave t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,wave,Complex.norm_exp_ofReal_mul_I,one_pow]
  have hi : (wave t).im = sin t := Complex.exp_ofReal_mul_I_im _
  rw [linRate,he,Complex.normSq_add,Complex.normSq_one,map_mul,map_mul,hw,
    Complex.normSq_I,Complex.normSq_ofReal,←pow_two,ha,one_mul ((starRingEnd ℂ) _),Complex.conj_re,
    Complex.re_ofReal_mul,Complex.I_mul_re,hi]
  ring

theorem sine_rates (t : ℝ) :
    linRate (sineAmplitude (-1)) t = 2 + 2*sin t ∧
    linRate (sineAmplitude 1) t = 2 - 2*sin t ∧
    linRate (sineAmplitude (-1)) t + linRate (sineAmplitude 1) t = 4 := by
  rw [sine_rate (by norm_num : (-1:ℝ)^2 = 1),sine_rate (by norm_num : (1:ℝ)^2 = 1)]
  constructor
  · ring
  constructor <;> ring

theorem sine_endpoints :
    linRate (sineAmplitude 1) (angle (1:Fin 4)) = 0 ∧
    linRate (sineAmplitude (-1)) (angle (3:Fin 4)) = 0 := by
  have h1 : angle (1:Fin 4) = π/2 := by norm_num [angle]; ring
  have h3 : angle (3:Fin 4) = π/2+π := by norm_num [angle]; ring
  rw [h1,h3,(sine_rates _).2.1,(sine_rates _).1,sin_add_pi,sin_pi_div_two]
  norm_num

theorem sine_example :
    let e := fun i : Fin 4 => 2*cos (angle i)
    let l := linRate (sineAmplitude 1) ∘ @angle 4
    let g := linRate (sineAmplitude (-1)) ∘ @angle 4
    let J := singleJumps (N := 4) (sineAmplitude (-1)) (sineAmplitude 1)
    let n := occRate l g
    let ρ := density n
    (∀ i, l i + g i = 4) ∧ n 1 = 1 ∧ n 3 = 0 ∧
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ¬ ρ.PosDef ∧
    total (modeH e) J ρ = 0 ∧
    (∀ σ : Op 4, σ.trace = 1 → total (modeH e) J σ = 0 → σ = ρ) ∧
    IsLeast (evenRates e l g) 4 ∧
    centeredNumber n 0 ≠ 0 ∧ par (centeredNumber n 0) = centeredNumber n 0 ∧
    adjModes e l g (centeredNumber n 0) = (-4:ℂ) • centeredNumber n 0 := by
  intro e l g J n ρ
  have ht (i : Fin 4) : l i + g i = 4 := (add_comm _ _).trans (sine_rates (angle i)).2.2
  have hp (i : Fin 4) : 0 < l i + g i := by rw [ht]; norm_num
  have hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1 :=
    occRate_mem (fun _ => Complex.normSq_nonneg _) (fun _ => Complex.normSq_nonneg _) hp
  have h1 : n 1 = 1 := by
    have hl : l 1 = 0 := sine_endpoints.1
    change g 1 / (l 1 + g 1) = 1
    exact (div_eq_one_iff_eq (hp 1).ne').mpr (by rw [hl,zero_add])
  have h3 : n 3 = 0 := by
    have hg : g 3 = 0 := sine_endpoints.2
    change g 3 / (l 3 + g 3) = 0
    rw [hg,zero_div]
  obtain ⟨hs,htr,hp',_⟩ := empty_mode hn 3 h3
  have hJ (σ : Op 4) : total (modeH e) J σ = modeGen e l g σ := single_modes _ _ _ _
  obtain ⟨hA,hP,hE,_⟩ := centered_eigen e l g hp 0
  refine ⟨ht,h1,h3,hs,htr,hp',by rw [hJ]; exact mode_stationary _ _ _ hp,?_,?_,hA,hP,?_⟩
  · intro σ hσ h0
    exact mode_unique _ _ _ hp σ hσ ((hJ σ).symm.trans h0)
  · have hm := even_gap e l g hp 0 (fun i => by rw [ht,ht])
    rwa [ht] at hm
  · rwa [←Complex.ofReal_add,ht,Complex.ofReal_ofNat] at hE

end PriceOfLocality.RingCAR
