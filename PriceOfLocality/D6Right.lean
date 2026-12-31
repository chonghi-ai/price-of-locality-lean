import PriceOfLocality.D6Line

/-! Right inequality of (7.2). The empty transverse tuple also realizes
every point of its (singleton) interval. -/
noncomputable section
namespace PriceOfLocality.Dim
open Real Set

theorem transverse {D : ℕ} {t : ℝ} (hl : -(D:ℝ) ≤ t) (hr : t ≤ D) :
    ∃ y : Pt D, (∑ j, cos (y j)) = t := by
  by_cases hd : D = 0
  · subst D
    refine ⟨0,?_⟩
    simp at hl hr ⊢
    exact le_antisymm hl hr
  have hp : 0 < (D:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd)
  have hc : t/D ∈ range cos := by
    rw [range_cos]
    exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩
  obtain ⟨s,hs⟩ := hc
  refine ⟨fun _ => s,?_⟩
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem nearest (D : ℕ) (μ : ℝ) :
    ∃ y : Pt D, 1 - |level μ y| = min 1 (↑(D+1) - |μ|/2 : ℝ) := by
  by_cases hp : (D:ℝ) ≤ μ/2
  · obtain ⟨y,hy⟩ := transverse (D:=D) (neg_le_self (by positivity)) le_rfl
    refine ⟨y,?_⟩
    rw [level,hy,abs_of_nonneg (sub_nonneg.mpr hp), abs_of_nonneg
      (by linarith [Nat.cast_nonneg (α:=ℝ) D] : 0 ≤ μ)]
    push_cast
    rw [min_eq_right (by linarith)]
    ring
  by_cases hn : μ/2 ≤ -(D:ℝ)
  · obtain ⟨y,hy⟩ := transverse (D:=D) le_rfl (neg_le_self (by positivity))
    refine ⟨y,?_⟩
    rw [level,hy,abs_of_nonpos (sub_nonpos.mpr hn),abs_of_nonpos
      (by linarith [Nat.cast_nonneg (α:=ℝ) D] : μ ≤ 0)]
    push_cast
    rw [min_eq_right (by linarith)]
    ring
  obtain ⟨y,hy⟩ := transverse (le_of_not_ge hn) (le_of_not_ge hp)
  refine ⟨y,?_⟩
  have hμ : |μ| ≤ 2*D := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [level,hy,sub_self,abs_zero,sub_zero]
  push_cast
  rw [min_eq_left (by linarith)]

theorem sandwich_right {D : ℕ} (hD : 1 ≤ D) (m : ℕ) (δ β : ℝ)
    {μ : ℝ} (hμ : |μ| < 2*D) :
    value D m δ β μ ≤ circValue m δ (β * min 1 (D - |μ|/2)) := by
  obtain ⟨d,rfl⟩ : ∃ d, D = d+1 := ⟨D-1,by omega⟩
  obtain ⟨y,hy⟩ := nearest d μ
  have hc : |level μ y| < 1 := by
    have hp : (0:ℝ) < min 1 (↑(d+1) - |μ|/2) := lt_min zero_lt_one (by linarith)
    linarith
  rw [← hy]
  refine le_trans ?_ (filling_sandwich m δ β hc).2
  have ht := fillValue_lub m δ β (level μ y)
  apply (value_lub _ _ _ _ _).2
  rintro _ (rfl | ⟨u,v,h,rfl⟩)
  · exact ht.1 (mem_insert _ _)
  · exact (h.restrict_ratio y).trans (ht.1 (mem_insert_of_mem _ ⟨_,_,h.on_line y,rfl⟩))

end PriceOfLocality.Dim
