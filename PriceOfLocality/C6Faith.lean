import PriceOfLocality.C6Correct
import PriceOfLocality.C6Embed

/-! Interior symbols have faithful local states.  The exact interpolants are
used algebraically for arbitrary symbols and as full-rank states only in the
interior case. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Real Topology

def interior (n : ℝ → ℝ) : Prop :=
  Function.Periodic n (2*π) ∧ Continuous n ∧ ∀ x, n x ∈ Set.Ioo (0:ℝ) 1

variable {n : ℝ → ℝ} {N m : ℕ} {X : Fam}

theorem interior.symb (hn : interior n) : symbol n :=
  ⟨hn.1,hn.2.1.aemeasurable,fun x => Set.Ioo_subset_Icc_self (hn.2.2 x)⟩

theorem interior.gap (hn : interior n) :
    ∃ ε > 0, ∀ x, n x ∈ Set.Icc ε (1-ε) := by
  have h : (Set.Icc (0:ℝ) (0+2*π)).Nonempty := Set.nonempty_Icc.mpr (by positivity)
  obtain ⟨a,_,ha⟩ := isCompact_Icc.exists_isMinOn h hn.2.1.continuousOn
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn h hn.2.1.continuousOn
  refine ⟨min (n a) (1-n b),lt_min (hn.2.2 a).1 (sub_pos.mpr (hn.2.2 b).2),?_⟩
  intro x
  obtain ⟨y,hy,he⟩ := hn.1.exists_mem_Ico (by positivity) x 0
  rw [he]
  constructor
  · exact (min_le_left _ _).trans (ha (Set.Ico_subset_Icc_self hy))
  · have hu : n y ≤ n b := hb (Set.Ico_subset_Icc_self hy)
    linarith [min_le_right (n a) (1-n b)]

theorem band_sum (m : ℕ) :
    (∑ d ∈ band m, π * |(d:ℝ)|) = π*m*(m+1) := by
  induction m with
  | zero =>
    rw [show band 0 = {0} by ext; simp [band_mem]]
    simp
  | succ m ih =>
    have hi : band (m+1) = insert (-((m:ℤ)+1)) (insert ((m:ℤ)+1) (band m)) := by
      ext d
      simp only [band_mem,mem_insert]
      omega
    rw [hi,sum_insert (by simp only [mem_insert,band_mem]; omega),
      sum_insert (by simp only [band_mem]; omega),ih]
    push_cast
    rw [abs_neg,abs_of_nonneg (by positivity)]
    ring

theorem corr_open [NeZero N] (hn : symbol n) {ε : ℝ}
    (hb : ∀ x, n x ∈ Set.Icc ε (1-ε)) (he : π*m*(m+1)/N < ε) (i : Fin N) :
    adjusted n m i ∈ Set.Ioo (0:ℝ) 1 := by
  have h := corr_bound hn m i
  rw [band_sum] at h
  obtain ⟨a,b⟩ := cell_bounds hn hb i
  obtain ⟨c,d⟩ := abs_lt.mp (h.trans_lt he)
  unfold adjusted
  exact ⟨by linarith,by linarith⟩

/-- First fix a sufficiently wide interpolation band, then take a sufficiently
large ring. This order of quantifiers preserves the interior bounds. -/
abbrev large : Filter (ℕ × ℕ) := atTop.curry atTop

def corr (n : ℝ → ℝ) (q : ℕ × ℕ) : Fin (q.2+1) → ℝ := adjusted n q.1

theorem exists_large {P : ℕ × ℕ → Prop} (h : ∀ᶠ q in large, P q) : ∃ q, P q := by
  obtain ⟨m,hm⟩ := (eventually_curry_iff.mp h).exists
  obtain ⟨l,hl⟩ := hm.exists
  exact ⟨(m,l),hl⟩

theorem ring_large (m : ℕ) : ∀ᶠ q in large, m < q.2+1 :=
  eventually_curry_iff.mpr (Eventually.of_forall fun _ =>
    (eventually_ge_atTop m).mono fun _ h => Nat.lt_succ_of_le h)

theorem interior.corr_pos (hn : interior n) :
    ∀ᶠ q in large, ∀ i, corr n q i ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨ε,hε,hb⟩ := hn.gap
  apply eventually_curry_iff.mpr
  refine Eventually.of_forall fun m => ?_
  have h : Tendsto (fun l : ℕ => π*m*(m+1)/((l+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [h.eventually (gt_mem_nhds hε)] with l hl
  exact corr_open hn.symb hb hl

theorem exact_band (hn : symbol n) (m : ℕ) :
    ∀ᶠ q in large, ∀ d : ℤ, d.natAbs ≤ m →
      (ringCov (corr n q)).1 d = (dataK n).1 d ∧ (ringCov (corr n q)).2 d = (dataK n).2 d := by
  apply eventually_curry_iff.mpr
  filter_upwards [eventually_ge_atTop m] with j hj
  filter_upwards [eventually_ge_atTop (2*j)] with l hl
  intro d hd
  exact ⟨match_mom hn (Nat.lt_succ_of_le hl) (hd.trans hj),mom_one_small (by omega)⟩

theorem exact_local (hn : symbol n) (hx : X ∈ localAlg) :
    ∀ᶠ q in large, ∀ t : ℤ, ev (density (corr n q)) (X t q.2) = omega (dataK n) X := by
  obtain ⟨⟨_,m,hm⟩,he⟩ := moment_rep hx
  filter_upwards [exact_band hn m] with q hq
  intro t
  rw [he]
  exact hm _ _ hq

theorem local_faithful (hn : interior n) (hx : X ∈ localAlg)
    (hz : (omega (dataK n) (star X*X)).re = 0) : Same X 0 := by
  obtain ⟨_,h⟩ := (eventually_curry_iff.mp
    (hn.corr_pos.and (exact_local hn.symb (localAlg.mul_mem (loc_star hx) hx)))).exists
  filter_upwards [h] with l hl
  intro t
  apply square_faithful hl.1
  exact (congrArg Complex.re (hl.2 t)).trans hz

end PriceOfLocality.Chain
