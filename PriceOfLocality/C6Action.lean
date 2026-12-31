import PriceOfLocality.C6Support
import PriceOfLocality.EMixed

/-! Local formal action. All sums over the integers are finite on the local
even domain. Translation may be moved from the jump to the observable. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Fin.CommRing

variable {K : Cov} {X Y L : Fam} {n : ℝ → ℝ}

theorem omega_zero (hk : available K) : omega K 0 = 0 := by
  simpa only [zero_smul,zero_mul] using omega_smul hk localAlg.one_mem 0

theorem omega_sum (hk : available K) {ι : Type} (s : Finset ι) {F : ι → Fam}
    (h : ∀ i ∈ s, F i ∈ localAlg) :
    omega K (∑ i ∈ s, F i) = ∑ i ∈ s, omega K (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,omega_zero hk]
  | insert i s h' ih =>
    have hu := fun j (hj : j ∈ s) => h j (mem_insert_of_mem hj)
    rw [sum_insert h',sum_insert h',omega_add hk (h i (mem_insert_self ..)) (loc_sum hu),ih hu]

theorem local_zero (hx : X ∈ localAlg) (h : ∀ᶠ l : ℕ in atTop, X 0 l = 0) : Same X 0 := by
  obtain ⟨w,hw⟩ := support_finite hx
  obtain ⟨m,hm⟩ := ((touching w w).image Int.natAbs).exists_le
  have hd : diameterLE w m := fun _ hx _ hy =>
    hm _ (mem_image.mpr ⟨_,touch_mem hx hy,rfl⟩)
  obtain ⟨l,hl,hu⟩ := (h.and (eventually_ge_atTop m)).exists
  exact (same_iff hd hw (locAlg _).zero_mem (Nat.lt_succ_of_le hu) 0).mpr hl

theorem supported.vanish {F : ℤ → Fam} {s : Finset ℤ} (hf : supported F s) {y : ℤ}
    (hy : y ∉ s) : Same (F y) 0 := by
  apply local_zero (hf.1 y)
  filter_upwards [hf.2.2,injective_large (insert y s)] with l hl hi
  apply hl
  intro h
  obtain ⟨z,hz,he⟩ := mem_image.mp h
  exact hy ((hi (mem_insert_of_mem hz) (mem_insert_self _ _) he) ▸ hz)

def averaged (b : Bool) (K : Cov) (L X : Fam) : ℂ :=
  ∑' y : ℤ, omega K (ActionOp b (tau y L) X)

def action {ι : Type} [Fintype ι] (K : Cov) (H : Fam) (J : ι → Fam) (X : Fam) :=
  Complex.I * averaged false K H X + ∑ i, averaged true K (J i) X

theorem averaged_finite (b : Bool) (hk : available K) (hl : L ∈ localAlg) (hx : X ∈ localAlg)
    (he : EvenObs X) :
    ∃ s : Finset ℤ, (∀ y ∉ s, Same (ActionOp b (tau y L) X) 0) ∧
      (∑ y ∈ s, ActionOp b (tau y L) X) ∈ localAlg ∧
      averaged b K L X = omega K (∑ y ∈ s, ActionOp b (tau y L) X) := by
  obtain ⟨v,hv⟩ := support_finite hl
  obtain ⟨w,hw⟩ := support_finite hx
  have h := (translated_support b hv hw he).2
  refine ⟨_,fun _ hy => h.vanish hy,loc_sum (fun i _ => h.1 i),?_⟩
  rw [omega_sum hk _ (fun i _ => h.1 i)]
  exact h.reduce hk

theorem averaged_move (b : Bool) (hk : available K) (hl : L ∈ localAlg) (hx : X ∈ localAlg) :
    averaged b K L X = ∑' y : ℤ, omega K (ActionOp b L (tau y X)) := by
  rw [averaged,← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro y
  change omega K (ActionOp b (tau (-y) L) X) = _
  rw [← omega_tau hk (loc_actionOp b (loc_tau _ hl) hx) y]
  congr 1
  funext t l
  cases b <;> simp only [ActionOp,tau,D,C,Pi.mul_apply,Pi.sub_apply,neg_add_cancel_left,
    Bool.false_eq_true,↓reduceIte]

theorem averaged_shift (b : Bool) (K : Cov) (L X : Fam) (s : ℤ) :
    averaged b K (tau s L) X = averaged b K L X := by
  unfold averaged
  conv_rhs => rw [← (Equiv.addLeft s).tsum_eq]
  apply tsum_congr
  intro y
  have e : tau y (tau s L) = tau (s+y) L := by funext t l; simp only [tau,add_assoc]
  rw [e]
  rfl

theorem mixed_expectation (hn : symbol n) (hx : X ∈ localAlg) (hy : Y ∈ localAlg)
    (hl : L ∈ localAlg) (he : EvenObs X) (hp : EvenObs Y) (ho : Same (twist L) (-L)) :
    omega (dataK n) (D (Y+L) X) =
      omega (dataK n) (D Y X) + omega (dataK n) (D L X) := by
  apply tendsto_nhds_unique (cell_local_limit hn (loc_D (localAlg.add_mem hy hl) hx) 0)
  apply Tendsto.congr' _ ((cell_local_limit hn (loc_D hy hx) 0).add
    (cell_local_limit hn (loc_D hl hx) 0))
  filter_upwards [he,hp,ho] with l ha hb hc
  exact (mixed_cancel (cell n) (A:=Y 0 l) (B:=L 0 l) (X:=X 0 l) (hb 0) (hc 0) (ha 0)).2.2.symm

theorem averaged_scalar (hk : available K) (hl : L ∈ localAlg) (hs : Scalar L)
    (hx : X ∈ localAlg) : averaged true K L X = 0 := by
  have h (s : ℤ) : Scalar (tau s L) := by
    obtain ⟨z,hz⟩ := hs
    exact ⟨z,hz.mono fun _ e t => e (s+t)⟩
  exact (tsum_eq_sum (s:=∅) fun y _ =>
    (omega_same hk (loc_D (loc_tau _ hl) hx) localAlg.zero_mem (scalar_D (h y) X)).trans (omega_zero hk)).trans (sum_empty)

end PriceOfLocality.Chain
