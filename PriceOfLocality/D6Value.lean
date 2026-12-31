import PriceOfLocality.D6Rate

/-! The finite-amplitude optimum on the full torus. Compactness follows by
simultaneous coordinate reduction; zero is inserted for the empty case. -/
noncomputable section
namespace PriceOfLocality.Dim
open Real Set
variable {D m : ℕ} {δ β μ r : ℝ} {u v : Pt D → ℝ}

def energy (μ : ℝ) (x : Pt D) : ℝ := 2 * ∑ i, cos (x i) - μ

def occupation (β μ : ℝ) (x : Pt D) : ℝ := 1/(1+exp (β * energy μ x))

def Feasible (m : ℕ) (δ β μ : ℝ) (u v : Pt D → ℝ) : Prop :=
  (∃ K, Rate m K u) ∧ (∃ L, Rate m L v) ∧ (∀ x, 0 < u x + v x) ∧
    ∀ x, |u x/(u x + v x) - occupation β μ x| ≤ δ

def totals (u v : Pt D → ℝ) : Set ℝ := range (fun x => u x + v x)

def ratio (u v : Pt D → ℝ) : ℝ := sInf (totals u v) / sSup (totals u v)

def values (D m : ℕ) (δ β μ : ℝ) : Set ℝ :=
  {r | ∃ u v : Pt D → ℝ, Feasible m δ β μ u v ∧ r = ratio u v}

def value (D m : ℕ) (δ β μ : ℝ) : ℝ := valueWithZero (values D m δ β μ)

theorem Feasible.extrema (h : Feasible m δ β μ u v) :
    IsLeast (totals u v) (sInf (totals u v)) ∧
    IsGreatest (totals u v) (sSup (totals u v)) := by
  obtain ⟨⟨_,hu⟩,⟨_,hv⟩,_⟩ := h
  have hc : IsCompact (totals u v) := by
    have he : totals u v = (fun x => u x + v x) '' Icc (0:Pt D) (fun _ => 2*π) := by
      apply Subset.antisymm
      · rintro _ ⟨x,rfl⟩
        exact ⟨reduce x,reduce_mem x,congrArg₂ (· + ·) (hu.periodic x) (hv.periodic x)⟩
      · exact image_subset_range _ _
    rw [he]
    exact isCompact_Icc.image (hu.continuous.add hv.continuous)
  have hn : (totals u v).Nonempty := ⟨_,0,rfl⟩
  exact ⟨hc.isLeast_sInf hn,hc.isGreatest_sSup hn⟩

theorem Feasible.bounds (h : Feasible m δ β μ u v) :
    0 < sInf (totals u v) ∧ sInf (totals u v) ≤ sSup (totals u v) ∧
      0 < sSup (totals u v) := by
  obtain ⟨⟨⟨x,hx⟩,hl⟩,hu⟩ := h.extrema
  have hp : 0 < sInf (totals u v) := hx ▸ h.2.2.1 x
  have hm := hl hu.1
  exact ⟨hp,hm,hp.trans_le hm⟩

theorem Feasible.ratio_mem (h : Feasible m δ β μ u v) : ratio u v ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos h.bounds.1 h.bounds.2.2,(div_le_one h.bounds.2.2).mpr h.bounds.2.1⟩

theorem Feasible.ratio_floor (h : Feasible m δ β μ u v) (hr : 0 ≤ r)
    (hs : ∀ x, r ≤ u x + v x ∧ u x + v x ≤ 1) : r ≤ ratio u v := by
  obtain ⟨⟨⟨x,hx⟩,_⟩,⟨⟨y,hy⟩,_⟩⟩ := h.extrema
  apply (le_div_iff₀ h.bounds.2.2).mpr
  rw [← hx, ← hy]
  exact (mul_le_of_le_one_right hr (hs y).2).trans (hs x).1

theorem values_mem (hr : r ∈ values D m δ β μ) : r ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨_,_,h,rfl⟩ := hr
  exact h.ratio_mem

theorem value_lub (D m : ℕ) (δ β μ : ℝ) :
    IsLUB (insert 0 (values D m δ β μ)) (value D m δ β μ) :=
  valueWithZero_spec (fun _ h => (values_mem h).2)

theorem value_mem (D m : ℕ) (δ β μ : ℝ) : value D m δ β μ ∈ Icc (0:ℝ) 1 :=
  valueWithZero_mem (fun _ h => (values_mem h).2)

theorem value_zero_iff (D m : ℕ) (δ β μ : ℝ) :
    value D m δ β μ = 0 ↔ ¬ ∃ u v : Pt D → ℝ, Feasible m δ β μ u v := by
  have ht := value_lub D m δ β μ
  constructor
  · rintro he ⟨u,v,h⟩
    exact h.ratio_mem.1.not_ge ((ht.1 (mem_insert_of_mem _ ⟨u,v,h,rfl⟩)).trans he.le)
  · intro hn
    refine le_antisymm (ht.2 ?_) (value_mem D m δ β μ).1
    rintro _ (rfl | ⟨u,v,h,_⟩)
    · exact le_rfl
    · exact False.elim (hn ⟨u,v,h⟩)

end PriceOfLocality.Dim
