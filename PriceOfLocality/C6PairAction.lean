import PriceOfLocality.C6Action

/-! All integer displacements. The Hamiltonian cancellation uses only
commutation with finite mode numbers, and the rate formula on the sampled
grid holds without a positivity assumption on the algebraic interpolant. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Fin.CommRing

def two (a b : ℤ) : Fam := star (c a) * c b

def S (K : Cov) (L : Fam) (d : ℤ) : ℂ := ∑' a : ℤ, omega K (D L (two a (a+d)))

theorem two_loc (a b : ℤ) : two a b ∈ locAlg ({a,b} : Finset ℤ) :=
  (locAlg _).mul_mem (loc_star (gen_mem (by simp))) (gen_mem (by simp))

theorem two_mem (a b : ℤ) : two a b ∈ localAlg := loc_le _ (two_loc a b)

theorem two_even (a b : ℤ) : EvenObs (two a b) := by
  apply Eventually.of_forall
  intro l t
  simp only [twist,two,Pi.star_apply,Pi.mul_apply,c_eval,par_mul,par_star,par_site,star_neg,neg_mul_neg]

theorem two_shift (d y : ℤ) : tau y (two 0 d) = two y (y+d) := by
  funext t l
  simp only [tau,two,Pi.star_apply,Pi.mul_apply,c_eval,Int.cast_add,Int.cast_zero,add_zero,add_assoc,
    add_comm]

theorem two_eval (d y : ℤ) (l : ℕ) : two y (y+d) 0 l = bilinear (y:Fin (l+1)) d := by
  simp only [two,Pi.star_apply,Pi.mul_apply,c_eval,Int.cast_add,Int.cast_zero,zero_add,bilinear]

theorem two_fin {l : ℕ} (d : ℤ) (y : Fin (l+1)) :
    two y.val (y.val+d) 0 l = bilinear y d := by rw [two_eval,Int.cast_natCast,Fin.cast_val_eq_self]

theorem two_support {L : Fam} {v : Finset ℤ} (hl : L ∈ locAlg v) (b : Bool) (d : ℤ) :
    supported (fun a => ActionOp b L (two a (a+d))) (touching v {0,d}) := by
  simpa only [two_shift] using (translated_support b hl (two_loc 0 d) (two_even 0 d)).1

theorem touching_pair (v : Finset ℤ) (d : ℤ) :
    touching v {0,d} = v ∪ v.image (fun a => a-d) := by
  ext a
  simp only [touching,mem_biUnion,mem_image,mem_union,mem_insert,mem_singleton]
  constructor
  · rintro ⟨y,hy,x,(rfl|rfl),rfl⟩
    · exact Or.inl (by simpa using hy)
    · exact Or.inr ⟨y,hy,rfl⟩
  · rintro (h|⟨y,hy,rfl⟩)
    · exact ⟨a,h,0,Or.inl rfl,sub_zero _⟩
    · exact ⟨y,hy,d,Or.inr rfl,rfl⟩

variable {K : Cov} {n : ℝ → ℝ} {H L : Fam} {m : ℕ}

theorem pair_average (hk : available K) (hl : L ∈ localAlg) (b : Bool) (u v : ℤ) :
    averaged b K L (two u v) = ∑' a : ℤ, omega K (ActionOp b L (two a (a+(v-u)))) := by
  rw [averaged_move b hk hl (two_mem u v)]
  conv_rhs => rw [← (Equiv.addLeft u).tsum_eq]
  apply tsum_congr
  intro y
  have e : tau y (two u v) = two (u+y) (u+y+(v-u)) := by
    rw [show u+y+(v-u) = v+y by ring]
    funext t l
    simp only [two,tau,c,gen,atom,Pi.star_apply,Pi.mul_apply,add_assoc]
  rw [e]
  rfl

theorem pair_average_D (hk : available K) (hl : L ∈ localAlg) (u v : ℤ) :
    averaged true K L (two u v) = S K L (v-u) := pair_average hk hl true u v

theorem hamiltonian_zero (hn : symbol n) (hh : H ∈ localAlg) (u v : ℤ) :
    averaged false (dataK n) H (two u v) = 0 := by
  rw [pair_average (symbol_available hn) hh]
  obtain ⟨w,hw⟩ := support_finite hh
  obtain ⟨q,he⟩ := exists_large ((two_support hw false (v-u)).exact hn)
  rw [← he,← ring_T (corr n q) (H 0 q.2) (v-u)]
  apply sum_congr rfl
  intro x _
  simp only [ActionOp,Bool.false_eq_true,↓reduceIte,C,Pi.sub_apply,Pi.mul_apply,two_fin]

theorem S_finite (hk : available K) {v : Finset ℤ} (hl : L ∈ locAlg v) (d : ℤ) :
    S K L d = ∑ a ∈ v ∪ v.image (fun a => a-d), omega K (D L (two a (a+d))) := by
  rw [← touching_pair]
  exact (two_support hl true d).reduce hk

theorem S_exact (hn : symbol n) (hl : L ∈ locAlg (win m)) (d : ℤ) :
    ∀ᶠ q in large, S (dataK n) L d = fMom (fun i =>
      G m n L (angle i)*(1-corr n q i) - Λ m n L (angle i)*corr n q i) d := by
  obtain ⟨w,hw⟩ := support_finite (loc_le _ hl)
  filter_upwards [(two_support hw true d).exact hn,match_rates hn hl,ring_large m] with q he hr hu
  refine he.symm.trans ?_
  rw [← (hr 0).1,← (hr 0).2,← ring_S (corr n q) hu (eval_local hl 0 _) d]
  apply sum_congr rfl
  intro x _
  simp only [ActionOp,↓reduceIte,D,two_fin]

end PriceOfLocality.Chain
