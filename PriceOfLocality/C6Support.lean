import PriceOfLocality.C6Disjoint

/-! Compatibility of finite translate sums with finite rings. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Topology Fin.CommRing

variable {X L : Fam} {W V : Set ℤ}

theorem loc_mono (h : W ⊆ V) : locAlg W ≤ locAlg V := by
  apply Algebra.adjoin_le
  rintro _ ⟨a,ha,rfl⟩
  exact gen_mem (h ha)

theorem support_finite (hx : X ∈ localAlg) : ∃ w : Finset ℤ, X ∈ locAlg w := by
  unfold localAlg locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨a,_,rfl⟩ := h
    exact ⟨{a.2},gen_mem (mem_singleton_self _)⟩
  | algebraMap z => exact ⟨∅,(locAlg _).algebraMap_mem z⟩
  | add x y _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u ∪ v,(locAlg _).add_mem (loc_mono (by simp) hu) (loc_mono (by simp) hv)⟩
  | mul x y _ _ a b =>
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    exact ⟨u ∪ v,(locAlg _).mul_mem (loc_mono (by simp) hu) (loc_mono (by simp) hv)⟩

def touching (v w : Finset ℤ) : Finset ℤ := v.biUnion fun y => w.image (fun x => y-x)

theorem touch_mem {v w : Finset ℤ} {x y : ℤ} (hy : y ∈ v) (hx : x ∈ w) :
    y-x ∈ touching v w := mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨x,hx,rfl⟩⟩

theorem injective_large (s : Finset ℤ) :
    ∀ᶠ l : ℕ in atTop, Set.InjOn (fun x : ℤ => (x:Fin (l+1))) s := by
  suffices ∀ᶠ l : ℕ in atTop, ∀ x ∈ s, ∀ y ∈ s, (x:Fin (l+1)) = (y:Fin (l+1)) → x = y from
    this.mono fun _ h _ hx _ hy => h _ hx _ hy
  apply (eventually_all_finset s).mpr
  intro x _
  apply (eventually_all_finset s).mpr
  intro y _
  filter_upwards [eventually_ge_atTop (y-x).natAbs] with l hl
  exact fin_inj (Nat.lt_succ_of_le hl)

def ActionOp (dissipative : Bool) (L X : Fam) : Fam := if dissipative then D L X else C L X

theorem loc_actionOp (b : Bool) (hl : L ∈ localAlg) (hx : X ∈ localAlg) :
    ActionOp b L X ∈ localAlg := by
  cases b
  · exact loc_C hl hx
  · exact loc_D hl hx

def supported (f : ℤ → Fam) (s : Finset ℤ) : Prop :=
  (∀ x, f x ∈ localAlg) ∧
  (∀ (l : ℕ) (x y : ℤ), (x:Fin (l+1)) = (y:Fin (l+1)) → f x 0 l = f y 0 l) ∧
  ∀ᶠ l : ℕ in atTop, ∀ x : ℤ,
    (x:Fin (l+1)) ∉ s.image (fun y : ℤ => (y:Fin (l+1))) → f x 0 l = 0

theorem translated_support {v w : Finset ℤ} (b : Bool) (hl : L ∈ locAlg v)
    (hx : X ∈ locAlg w) (he : EvenObs X) :
    supported (fun y => ActionOp b L (tau y X)) (touching v w) ∧
    supported (fun y => ActionOp b (tau y L) X) (touching w v) := by
  have a := loc_le _ hl
  have u := loc_le _ hx
  constructor
  · refine ⟨fun _ => loc_actionOp b a (loc_tau _ u),?_,?_⟩
    · intro l x y h
      cases b <;> simp only [ActionOp,D,C,tau,add_zero,Pi.sub_apply,Pi.mul_apply,
        Bool.false_eq_true,↓reduceIte,eval_eq u h]
    · filter_upwards [he] with l h
      intro y hy
      have hd (z : ℤ) (hz : z ∈ (v:Set ℤ)) (r : ℤ) (hr : r ∈ (w:Set ℤ))
          (eq : ((z+0:ℤ):Fin (l+1)) = ((r+(y+0):ℤ):Fin (l+1))) : False := by
        apply hy
        refine mem_image.mpr ⟨z-r,touch_mem hz hr,?_⟩
        simp only [add_zero,Int.cast_add] at eq
        rw [Int.cast_sub,eq,add_sub_cancel_left]
      have h0 := even_off hl hx 0 (y+0) (h _) hd
      cases b
      · exact h0.2
      · exact h0.1
  · refine ⟨fun _ => loc_actionOp b (loc_tau _ a) u,?_,?_⟩
    · intro l x y h
      cases b <;> simp only [ActionOp,D,C,tau,add_zero,Pi.sub_apply,Pi.mul_apply,
        Bool.false_eq_true,↓reduceIte,eval_eq a h]
    · filter_upwards [he] with l h
      intro y hy
      have hd (z : ℤ) (hz : z ∈ (v:Set ℤ)) (r : ℤ) (hr : r ∈ (w:Set ℤ))
          (eq : ((z+(y+0):ℤ):Fin (l+1)) = ((r+0:ℤ):Fin (l+1))) : False := by
        apply hy
        refine mem_image.mpr ⟨r-z,touch_mem hr hz,?_⟩
        simp only [add_zero,Int.cast_add] at eq
        rw [Int.cast_sub,← eq,add_sub_cancel_left]
      have h0 := even_off hl hx (y+0) 0 (h _) hd
      cases b
      · exact h0.2
      · exact h0.1

variable {f : ℤ → Fam} {s : Finset ℤ} {K : Cov} {p : ArrayN}

theorem supported.zero (hf : supported f s) (hk : available K) (x : ℤ) (hx : x ∉ s) :
    omega K (f x) = 0 := by
  obtain ⟨p,hp⟩ := hk
  apply tendsto_nhds_unique (local_limit hp (hf.1 x) 0)
  apply tendsto_const_nhds.congr'
  filter_upwards [hf.2.2,injective_large (insert x s)] with l hl hi
  have h : (x:Fin (l+1)) ∉ s.image (fun y : ℤ => (y:Fin (l+1))) := by
    intro e
    obtain ⟨y,hy,he⟩ := mem_image.mp e
    exact hx ((hi (mem_insert_of_mem hy) (mem_insert_self _ _) he) ▸ hy)
  rw [hl x h]
  simp [ev]

theorem supported.reduce (hf : supported f s) (hk : available K) :
    (∑' x : ℤ, omega K (f x)) = ∑ x ∈ s, omega K (f x) := tsum_eq_sum (hf.zero hk)

theorem supported.compress (hf : supported f s) :
    ∀ᶠ l : ℕ in atTop, ∀ p : Fin (l+1) → ℝ,
    (∑ x : Fin (l+1), ev (density p) (f x.val 0 l)) = ∑ x ∈ s, ev (density p) (f x 0 l) := by
  filter_upwards [hf.2.2,injective_large s] with l hl hi
  intro p
  rw [← sum_subset (subset_univ (s.image (fun y : ℤ => (y:Fin (l+1))))) ?_,sum_image hi]
  · apply sum_congr rfl
    intro x _
    rw [hf.2.1 l _ x (by rw [Int.cast_natCast,Fin.cast_val_eq_self])]
  · intro x _ hx
    rw [hl _ (by simpa using hx)]
    simp [ev]

theorem supported.limit (hf : supported f s) (hp : samples K p) :
    Tendsto (fun l => ∑ x : Fin (l+1), ev (density (p l)) (f x.val 0 l)) atTop
      (𝓝 (∑' x : ℤ, omega K (f x))) := by
  rw [hf.reduce ⟨_,hp⟩]
  apply Tendsto.congr' _ (tendsto_finset_sum s fun x _ => local_limit hp (hf.1 x) 0)
  filter_upwards [hf.compress] with l hl
  exact (hl _).symm

theorem supported.exact {n : ℝ → ℝ} (hf : supported f s) (hn : symbol n) :
    ∀ᶠ q in large, (∑ x : Fin (q.2+1), ev (density (corr n q)) (f x.val 0 q.2)) =
      ∑' x : ℤ, omega (dataK n) (f x) := by
  rw [hf.reduce (symbol_available hn)]
  have h : ∀ᶠ q in large, ∀ x ∈ s, ev (density (corr n q)) (f x 0 q.2) =
      omega (dataK n) (f x) := (eventually_all_finset s).mpr fun x _ =>
    (exact_local hn (hf.1 x)).mono fun _ hq => hq _
  have he : ∀ᶠ q in large, ∀ p : Fin (q.2+1) → ℝ,
      (∑ x : Fin (q.2+1), ev (density p) (f x.val 0 q.2)) =
        ∑ x ∈ s, ev (density p) (f x 0 q.2) :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => hf.compress)
  filter_upwards [he,h] with q hq h'
  exact (hq _).trans (sum_congr rfl h')

end PriceOfLocality.Chain
