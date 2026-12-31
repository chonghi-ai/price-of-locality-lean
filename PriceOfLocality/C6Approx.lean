import PriceOfLocality.C6Cell

/-! Quantitative moment convergence and convergence of the cell-average states. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Real MeasureTheory Filter Topology

variable {N : ℕ} {n : ℝ → ℝ}

theorem int_symbol (hn : symbol n) (a b : ℝ) :
    IntervalIntegrable (fun x => (n x:ℂ)) volume a b :=
  intervalIntegrable_iff.mpr (Integrable.ofReal (intervalIntegrable_iff.mp (symbol_integrable hn a b)))

theorem int_mom (hn : symbol n) (d : ℤ) (a b : ℝ) :
    IntervalIntegrable (fun x => (n x:ℂ)*charW d x) volume a b :=
  (int_symbol hn a b).mul_continuousOn (char_cont d).continuousOn

theorem one_defect (hn : symbol n) (d : ℤ) (i : Fin N) :
    ‖((∫ x in edge N i.val..edge N (i.val+1), n x):ℂ)*charW d (angle i) -
      ∫ x in edge N i.val..edge N (i.val+1), (n x:ℂ)*charW d x‖ ≤
    π/N * |(d:ℝ)| * (2*π/N) := by
  rw [← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub ((int_symbol hn _ _).mul_const _) (int_mom hn _ _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := π/N * |(d:ℝ)|) ?_).trans ?_
  · intro x hx
    rw [Set.uIoc_of_le (cell_le _ _)] at hx
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn.2.2 x).1]
    apply (mul_le_of_le_one_left (norm_nonneg _) (hn.2.2 x).2).trans
    exact (char_dist _ _ _).trans
      (mul_le_mul_of_nonneg_right (cell_close i ⟨hx.1.le,hx.2⟩) (abs_nonneg _))
  · rw [cell_length,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*π/N)]

theorem split_mom (hn : symbol n) (d : ℤ) (N : ℕ) [NeZero N] :
    ∑ i : Fin N, ∫ x in edge N i.val..edge N (i.val+1), (n x:ℂ)*charW d x =
      ∫ x in -π..π, (n x:ℂ)*charW d x := by
  have he : edge N N = edge N 0 + 2*π := by
    have ne : (N:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    unfold edge
    push_cast
    field_simp
    ring
  have hp : Function.Periodic (fun x => (n x:ℂ)*charW d x) (2*π) := by
    intro x
    dsimp only
    rw [hn.1 x,char_periodic d x]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∫ x in edge N j..edge N (j+1), (n x:ℂ)*charW d x),
    intervalIntegral.sum_integral_adjacent_intervals (a := edge N) (fun _ _ => int_mom hn d _ _),
    he, hp.intervalIntegral_add_eq _ (-π), show -π + 2*π = π by ring]

theorem cell_error (hn : symbol n) (d : ℤ) (N : ℕ) [NeZero N] :
    ‖fMom (N:=N) (cell n) d - four n d‖ ≤ π * |(d:ℝ)| / N := by
  have hp : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ne : (N:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have h : fMom (N:=N) (cell n) d = ((2*π:ℝ):ℂ)⁻¹ * ∑ i : Fin N,
      ((∫ x in edge N i.val..edge N (i.val+1), n x):ℂ) * charW d (angle i) := by
    rw [fMom,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [cell,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,intervalIntegral.integral_ofReal]
    field_simp
  rw [h,four,← split_mom hn d N,← mul_sub,← sum_sub_distrib,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2*π)]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => one_defect hn d i))
    (by positivity)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem cell_converges (hn : symbol n) (d : ℤ) :
    Tendsto (fun l : ℕ => fMom (N:=l+1) (cell n) d) atTop (𝓝 (four n d)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun l => cell_error hn d (l+1))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

theorem one_converges (d : ℤ) :
    Tendsto (fun l : ℕ => fMom (N:=l+1) (fun _ => 1) d) atTop
      (𝓝 (if d = 0 then 1 else 0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop d.natAbs] with l hl
  exact (mom_one_small (by omega)).symm

theorem cell_samples (hn : symbol n) : samples (dataK n) (fun _ => cell n) :=
  (tendsto_pi_nhds.mpr (cell_converges hn)).prodMk_nhds (tendsto_pi_nhds.mpr one_converges)

theorem symbol_available (hn : symbol n) : available (dataK n) := ⟨_,cell_samples hn⟩

theorem cell_local_limit (hn : symbol n) {X : Fam} (hx : X ∈ localAlg) (t : ℤ) :
    Tendsto (fun l => ev (density (cell n)) (X t l)) atTop (𝓝 (omega (dataK n) X)) :=
  local_limit (cell_samples hn) hx t

theorem symbol_positive (hn : symbol n) {X : Fam} (hx : X ∈ localAlg) :
    0 ≤ (omega (dataK n) (star X*X)).re ∧
      ((omega (dataK n) (star X*X)).re : ℂ) = omega (dataK n) (star X*X) :=
  omega_positive (cell_samples hn) (fun _ => cell_mem hn) hx

end PriceOfLocality.Chain
