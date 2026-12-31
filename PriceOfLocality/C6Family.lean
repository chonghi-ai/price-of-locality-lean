import PriceOfLocality.C6Word

/-! Local CAR polynomials represented on every translated finite ring. Equality of
infinite-chain observables means eventual equality on collision-free rings. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Fin.CommRing Filter

abbrev Fam := ℤ → ∀ l : ℕ, Op (l+1)
def gen (a : Atom) : Fam := fun t _ => atom t a
def c (x : ℤ) : Fam := gen (false,x)
def mon (w : List Atom) : Fam := fun t _ => word t w
def locAlg (W : Set ℤ) : Subalgebra ℂ Fam :=
  Algebra.adjoin ℂ {X | ∃ a : Atom, a.2 ∈ W ∧ X = gen a}
def localAlg : Subalgebra ℂ Fam := locAlg Set.univ
def win (m : ℕ) : Set ℤ := Set.Icc 0 (m:ℤ)
def tau (s : ℤ) (X : Fam) : Fam := fun t => X (s+t)
def twist (X : Fam) : Fam := fun t l => par (X t l)
def Same (X Y : Fam) : Prop := ∀ᶠ l : ℕ in atTop, ∀ t : ℤ, X t l = Y t l
def Scalar (X : Fam) : Prop := ∃ z : ℂ, Same X (z • (1 : Fam))

theorem gen_star (a : Atom) : star (gen a) = gen (!a.1,a.2) := by
  funext t l
  change star (atom t a) = atom t (!a.1,a.2)
  rcases a with ⟨b,i⟩
  cases b <;> simp [atom,op]

theorem c_star (x : ℤ) : star (c x) = gen (true,x) := gen_star _

theorem gen_mem {W : Set ℤ} {a : Atom} (ha : a.2 ∈ W) : gen a ∈ locAlg W :=
  Algebra.subset_adjoin ⟨a,ha,rfl⟩

theorem c_mem (x : ℤ) : c x ∈ localAlg := gen_mem (Set.mem_univ _)

theorem loc_le (W : Set ℤ) : locAlg W ≤ localAlg := by
  apply Algebra.adjoin_le
  rintro _ ⟨a,_,rfl⟩
  exact gen_mem (Set.mem_univ _)

theorem loc_star {W : Set ℤ} {X : Fam} (hx : X ∈ locAlg W) : star X ∈ locAlg W := by
  unfold locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨a,ha,rfl⟩
    rw [gen_star]
    exact gen_mem ha
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    exact (locAlg W).smul_mem (locAlg W).one_mem _
  | add x y _ _ a b => rw [star_add]; exact (locAlg W).add_mem a b
  | mul x y _ _ a b => rw [star_mul]; exact (locAlg W).mul_mem b a

theorem loc_twist {W : Set ℤ} {X : Fam} (hx : X ∈ locAlg W) : twist X ∈ locAlg W := by
  unfold locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨a,ha,rfl⟩
    rw [show twist (gen a) = - gen a from funext fun _ => funext fun _ => par_op _ _]
    exact (locAlg W).neg_mem (gen_mem ha)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one,show twist (r • 1) = r • (1:Fam) from
      funext fun _ => funext fun l => (par_smul r (1:Op (l+1))).trans (by rw [par_one];rfl)]
    exact (locAlg W).smul_mem (locAlg W).one_mem _
  | add x y _ _ a b =>
    rw [show twist (x+y) = twist x + twist y from funext fun _ => funext fun _ => par_add _ _]
    exact (locAlg W).add_mem a b
  | mul x y _ _ a b =>
    rw [show twist (x*y) = twist x * twist y from funext fun _ => funext fun _ => par_mul _ _]
    exact (locAlg W).mul_mem a b

theorem loc_tau (s : ℤ) {X : Fam} (hx : X ∈ localAlg) : tau s X ∈ localAlg := by
  unfold localAlg locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨a,_,rfl⟩
    rw [show tau s (gen a) = gen (a.1,a.2+s) by
      funext t l
      change atom (s+t) a = atom t (a.1,a.2+s)
      simp only [atom,add_assoc]]
    exact gen_mem (Set.mem_univ _)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact localAlg.smul_mem localAlg.one_mem r
  | add x y _ _ a b => exact localAlg.add_mem a b
  | mul x y _ _ a b => exact localAlg.mul_mem a b

theorem eval_local {m : ℕ} {X : Fam} (hx : X ∈ locAlg (win m)) (t : ℤ) (l : ℕ) :
    X t l ∈ arcAlg m (t:Fin (l+1)) := by
  unfold locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨⟨b,j⟩,hj,rfl⟩
    change 0 ≤ j ∧ j ≤ (m:ℤ) at hj
    apply Algebra.subset_adjoin
    refine ⟨⟨j.toNat, by omega⟩, ?_⟩
    have hcast : ((j+t:ℤ):Fin (l+1)) = (t:Fin (l+1)) + (j.toNat:Fin (l+1)) := by
      rw [Int.cast_add,add_comm (j:Fin (l+1)),← Int.cast_natCast, Int.toNat_of_nonneg hj.1]
    cases b <;> simp [gen,atom,op,hcast]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact (arcAlg m (t:Fin (l+1))).smul_mem (arcAlg m _).one_mem r
  | add x y _ _ a b => exact (arcAlg m _).add_mem a b
  | mul x y _ _ a b => exact (arcAlg m _).mul_mem a b

theorem mon_nil : mon [] = 1 := rfl
theorem mon_cons (a : Atom) (w : List Atom) : mon (a::w) = gen a * mon w := rfl
theorem mon_snoc (w : List Atom) (a : Atom) : mon (w++[a]) = mon w * gen a := by
  funext t l
  change word t (w++[a]) = word t w * atom t a
  rw [word_app,word_cons,word_nil,mul_one]

theorem local_induction {p : Fam → Prop} (mono : ∀ w, p (mon w))
    (add : ∀ X Y, p X → p Y → p (X+Y)) (smul : ∀ z : ℂ, ∀ X, p X → p (z • X))
    {X : Fam} (hx : X ∈ localAlg) : p X := by
  suffices H : ∀ Y, (∀ w, p (mon w * Y)) → ∀ w, p (mon w * (X * Y)) by
    simpa only [mon_nil,one_mul,mul_one] using H 1 (by simpa only [mul_one] using mono) []
  unfold localAlg locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨a,_,rfl⟩
    intro Y hy w
    rw [← mul_assoc,← mon_snoc]
    exact hy _
  | algebraMap r =>
    intro Y hy w
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm]
    exact smul _ _ (hy _)
  | add x y _ _ a b =>
    intro Y hy w
    rw [add_mul,mul_add]
    exact add _ _ (a _ hy w) (b _ hy w)
  | mul x y _ _ a b =>
    intro Y hy w
    rw [mul_assoc]
    exact a _ (b _ hy) w

end PriceOfLocality.Chain
