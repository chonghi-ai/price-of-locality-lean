import PriceOfLocality.Q6Path
import PriceOfLocality.Q6Dual
import PriceOfLocality.Q6Rank

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

theorem diff_expansion {H : Mat k} (h : H.IsHermitian) (X : Op k) :
    diff H X = ∑ r, (h.eigenvalues r : ℂ) •
      grad (star (rot h.eigenvectorUnitary r)) (grad (rot h.eigenvectorUnitary r) X) := by
  simp only [diff,diag_expansion h,rot,rank_expansion,Finset.smul_sum,Finset.sum_smul,
    smul_smul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  congr 1
  ring

theorem diff_bound {H : Mat k} (h : H.IsHermitian) {ρ X : Op k}
    (hr : valid ρ) (hx : effect X) : |(ev ρ (diff H X)).re| ≤ traceNorm h := by
  rw [diff_expansion h,ev_sum,Complex.re_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  rw [ev_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (rank_bound hr (rot_car _ _) hx)

theorem state_change {C D : Mat k} (hc : admissible C) (hd : admissible D)
    {ρ σ X : Op k} (hρ : gaussian C ρ) (hσ : gaussian D σ) (hx : effect X) :
    |(ev (σ-ρ) X).re| ≤ traceNorm (hd.1.sub hc.1) := by
  obtain ⟨r,hr⟩ := gaussian_path hc hd
  have e0 : r 0 = ρ := gaussian_unique (C:=C) (by
    simpa [segment] using hr 0 (Set.left_mem_Icc.mpr zero_le_one)) hρ
  have e1 : r 1 = σ := gaussian_unique (C:=D) (by
    simpa [segment,add_comm] using hr 1 (Set.right_mem_Icc.mpr zero_le_one)) hσ
  have step (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun t => (ev (r t) X).re) (ev (r x) (diff (D-C) X)).re
        (Set.Icc (0:ℝ) 1) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x (path_diff C (D-C) r hr h X)
  have lim := norm_image_sub_le_of_norm_deriv_le_segment_01' step
    (C := traceNorm (hd.1.sub hc.1)) fun t ht => by
      rw [Real.norm_eq_abs]
      exact diff_bound _ (hr t ⟨ht.1,ht.2.le⟩).1 hx
  simpa only [Real.norm_eq_abs,e0,e1,ev,sub_mul,trace_sub,Complex.sub_re] using lim

theorem packet_expect {C : Mat k} {ρ : Op k} (h : gaussian C ρ) (u : Fin k → ℂ) :
    (ev ρ (star (packet u) * packet u)).re = form C u := by
  simp only [packet,star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,ev_sum,ev_smul,gaussian_cov h,form,mul_assoc]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem marginal_bounds {C D : Mat k} (hc : admissible C) (hd : admissible D)
    {ρ σ : Op k} (hρ : gaussian C ρ) (hσ : gaussian D σ) :
    2*opNorm (hd.1.sub hc.1) ≤ traceNorm (hσ.1.1.1.sub hρ.1.1.1) ∧
    traceNorm (hσ.1.1.1.sub hρ.1.1.1) ≤ 2*traceNorm (hd.1.sub hc.1) := by
  have ht : trace (σ-ρ) = 0 := by rw [trace_sub,hρ.1.2.1,hσ.1.2.1,sub_self]
  have H := hd.1.sub hc.1
  have hA := hσ.1.1.1.sub hρ.1.1.1
  constructor
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2),opNorm_le]
    refine ⟨by unfold traceNorm; positivity,fun j => ?_⟩
    let v (i : Fin k) := H.eigenvectorUnitary.val i j
    have b := test_bound hA ht (rot_car H.eigenvectorUnitary j).prod
    have eq : (ev (σ-ρ) (star (packet v) * packet v)).re = form (D-C) v := by
      rw [show ev (σ-ρ) (star (packet v)*packet v) = ev σ (star (packet v)*packet v) -
          ev ρ (star (packet v)*packet v) by rw [ev,ev,ev,sub_mul,trace_sub],
        Complex.sub_re,packet_expect hσ,packet_expect hρ]
      simp only [form,sub_apply,mul_sub,sum_sub_distrib,Complex.sub_re]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← form_eigen H j,← eq]
    exact b
  · obtain ⟨X,hx,he⟩ := test_exists hA ht
    rw [he]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (state_change hc hd hρ hσ hx))
      (by norm_num)

theorem marginal_accuracy {C D : Mat k} (hc : admissible C) (hd : admissible D)
    {ρ σ : Op k} (hρ : gaussian C ρ) (hσ : gaussian D σ) {δ : ℝ}
    (h0 : 0 ≤ δ) (h : ∀ u, |form (D-C) u| ≤ δ * size u) :
    2*opNorm (hd.1.sub hc.1) ≤ traceNorm (hσ.1.1.1.sub hρ.1.1.1) ∧
    traceNorm (hσ.1.1.1.sub hρ.1.1.1) ≤ 2*traceNorm (hd.1.sub hc.1) ∧
    2*traceNorm (hd.1.sub hc.1) ≤ 2*k*δ := by
  obtain ⟨h1,h2⟩ := marginal_bounds hc hd hρ hσ
  refine ⟨h1,h2,?_⟩
  have op : opNorm (hd.1.sub hc.1) ≤ δ := by
    rw [opNorm_le]
    refine ⟨h0,fun i => ?_⟩
    have b := h (fun j => (hd.1.sub hc.1).eigenvectorUnitary.val j i)
    rwa [form_eigen,col_size,mul_one] at b
  have hd' := trace_dim (hd.1.sub hc.1)
  rw [Fintype.card_fin] at hd'
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd'.trans (mul_le_mul_of_nonneg_left op
    (by positivity))) (by norm_num)


end PriceOfLocality.Marginal
