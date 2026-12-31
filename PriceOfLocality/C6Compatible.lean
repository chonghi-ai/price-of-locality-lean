import PriceOfLocality.C6Approx
import PriceOfLocality.FLocalExample
import PriceOfLocality.FFaith

/-! Collision-free finite evaluations of the local algebra. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Fin.CommRing Filter

def inSet (W : Set ℤ) (w : List Atom) : Prop := ∀ a ∈ w, a.2 ∈ W
def agree (W : Set ℤ) (K L : Cov) : Prop := ∀ x ∈ W, ∀ y ∈ W,
  K.1 (x-y) = L.1 (x-y) ∧ K.2 (x-y) = L.2 (x-y)

variable {W : Set ℤ} {X Y : Fam} {K L : Cov}

theorem agree_pair (h : agree W K L) {a b : Atom} (ha : a.2 ∈ W) (hb : b.2 ∈ W) :
    pair K a b = pair L a b := by
  simp only [pair,(h _ ha _ hb).1,(h _ ha _ hb).2,(h _ hb _ ha).1]

theorem inSet_cons (a : Atom) (w : List Atom) :
    inSet W (a::w) ↔ a.2 ∈ W ∧ inSet W w := by simp [inSet]

theorem inSet_app (p s : List Atom) :
    inSet W (p++s) ↔ inSet W p ∧ inSet W s := by simp [inSet,or_imp,forall_and]

theorem agree_wick (h : agree W K L) (k : ℕ) (w : List Atom) (hw : inSet W w) :
    wick K k w = wick L k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    cases w with
    | nil => rfl
    | cons a s =>
      obtain ⟨ha,hs⟩ := (inSet_cons a s).mp hw
      clear hw
      suffices ∀ p : List Atom, inSet W p →
          firstPair K (wick K k) a p s = firstPair L (wick L k) a p s from
        this [] (by simp [inSet])
      induction s with
      | nil => exact fun _ _ => rfl
      | cons b s js =>
        intro p hp
        obtain ⟨hb,ht⟩ := (inSet_cons b s).mp hs
        rw [firstPair,firstPair,agree_pair h ha hb,ih (p++s) ((inSet_app _ _).mpr ⟨hp,ht⟩),
          js ht (p++[b]) ((inSet_app _ _).mpr ⟨hp,by simpa [inSet] using hb⟩)]

theorem loc_induction {p : Fam → Prop} (mono : ∀ w, inSet W w → p (mon w))
    (add : ∀ X Y, p X → p Y → p (X+Y)) (smul : ∀ z : ℂ, ∀ X, p X → p (z • X))
    (hx : X ∈ locAlg W) : p X := by
  suffices H : ∀ Y, (∀ w, inSet W w → p (mon w * Y)) → ∀ w, inSet W w → p (mon w * (X * Y)) by
    simpa only [mon_nil,one_mul,mul_one] using
      H 1 (by simpa only [mul_one] using mono) [] (by simp [inSet])
  unfold locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with ⟨a,ha,rfl⟩
    intro Y hy w hw
    rw [← mul_assoc,← mon_snoc]
    exact hy _ ((inSet_app _ _).mpr ⟨hw, by simpa [inSet] using ha⟩)
  | algebraMap r =>
    intro Y hy w hw
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm]
    exact smul _ _ (hy _ hw)
  | add x y _ _ a b =>
    intro Y hy w hw
    rw [add_mul,mul_add]
    exact add _ _ (a _ hy w hw) (b _ hy w hw)
  | mul x y _ _ a b =>
    intro Y hy w hw
    rw [mul_assoc]
    exact a _ (b _ hy) w hw

theorem agree_finite {l j : ℕ} {p : Fin (l+1) → ℝ} {q : Fin (j+1) → ℝ}
    (h : agree W (ringCov p) (ringCov q)) (hx : X ∈ locAlg W) (t s : ℤ) :
    ev (density p) (X t l) = ev (density q) (X s j) := by
  refine loc_induction (p := fun A => ev (density p) (A t l) = ev (density q) (A s j)) ?_ ?_ ?_ hx
  · intro w hw
    rw [mon,wick_finite p _ w.length _ le_rfl,mon,wick_finite q _ w.length _ le_rfl]
    exact agree_wick h _ _ hw
  · intro A B ha hb
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,ev_add,ev_add,ha,hb]
  · intro z A ha
    rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,ev_smul,ev_smul,ha]

theorem agree_local {l : ℕ} {p : Fin (l+1) → ℝ}
    (hk : available K) (h : agree W (ringCov p) K) (hx : X ∈ locAlg W) (t : ℤ) :
    ev (density p) (X t l) = omega K X := by
  suffices H : X ∈ localAlg ∧ ev (density p) (X t l) = omega K X from H.2
  refine loc_induction (p := fun A => A ∈ localAlg ∧ ev (density p) (A t l) = omega K A) ?_ ?_ ?_ hx
  · intro w hw
    refine ⟨mon_mem _,?_⟩
    rw [omega_wick hk,mon,wick_finite p _ w.length _ le_rfl]
    exact agree_wick h _ _ hw
  · rintro A B ⟨ha,ea⟩ ⟨hb,eb⟩
    refine ⟨localAlg.add_mem ha hb,?_⟩
    rw [Pi.add_apply,Pi.add_apply,ev_add,ea,eb,omega_add hk ha hb]
  · rintro z A ⟨ha,ea⟩
    refine ⟨localAlg.smul_mem ha z,?_⟩
    rw [Pi.smul_apply,Pi.smul_apply,ev_smul,ea,omega_smul hk ha]

theorem arc_onto {m l : ℕ} {t : ℤ} {A : Op (l+1)} (ha : A ∈ arcAlg m (t:Fin (l+1))) :
    ∃ X ∈ locAlg (win m), X t l = A := by
  unfold arcAlg at ha
  induction ha using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j,hj⟩ := h
    have hm : c (j.val:ℤ) ∈ locAlg (win m) :=
      gen_mem (by change 0 ≤ (j.val:ℤ) ∧ _; exact ⟨by omega,by change (j.val:ℤ) ≤ m; omega⟩)
    have he : c (j.val:ℤ) t l = site ann ((t:Fin (l+1)) + (j.val:Fin (l+1))) := by
      simp [c,gen,atom,op,add_comm]
    rcases hj with rfl|rfl
    · exact ⟨_,hm,he⟩
    · exact ⟨_,loc_star hm,congrArg star he⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_,(locAlg _).smul_mem (locAlg _).one_mem z,rfl⟩
  | add x y _ _ a b =>
    obtain ⟨X,hx,rfl⟩ := a
    obtain ⟨Y,hy,rfl⟩ := b
    exact ⟨_,(locAlg _).add_mem hx hy,rfl⟩
  | mul x y _ _ a b =>
    obtain ⟨X,hx,rfl⟩ := a
    obtain ⟨Y,hy,rfl⟩ := b
    exact ⟨_,(locAlg _).mul_mem hx hy,rfl⟩

end PriceOfLocality.Chain
