import PriceOfLocality.C6Modes

/-! The local even domain and finite support of the action. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Fin.CommRing

def EvenObs (X : Fam) := Same (twist X) X
def D (L X : Fam) : Fam := fun t l => adjD (L t l) (X t l)
def C (H X : Fam) : Fam := H * X - X * H

variable {X L : Fam} {W V : Set ℤ} {l : ℕ}

theorem loc_D (hl : L ∈ locAlg W) (hx : X ∈ locAlg W) : D L X ∈ locAlg W :=
  loc_sub ((locAlg W).mul_mem ((locAlg W).mul_mem (loc_star hl) hx) hl)
    ((locAlg W).smul_mem ((locAlg W).add_mem
      ((locAlg W).mul_mem ((locAlg W).mul_mem (loc_star hl) hl) hx)
      ((locAlg W).mul_mem hx ((locAlg W).mul_mem (loc_star hl) hl))) (1/2:ℂ))

theorem loc_C (hl : L ∈ locAlg W) (hx : X ∈ locAlg W) : C L X ∈ locAlg W :=
  loc_sub ((locAlg W).mul_mem hl hx) ((locAlg W).mul_mem hx hl)

theorem eval_eq (hx : X ∈ localAlg) {t s : ℤ} (h : (t:Fin (l+1)) = (s:Fin (l+1))) :
    X t l = X s l := by
  unfold localAlg locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a,_,rfl⟩ := hx
    simp only [gen,atom,Int.cast_add,h]
  | algebraMap z => rw [Algebra.algebraMap_eq_smul_one]; rfl
  | add x y _ _ a b => simp only [Pi.add_apply,a,b]
  | mul x y _ _ a b => simp only [Pi.mul_apply,a,b]

theorem op_off {u v : Fin (l+1)} (hu : u ≠ v) (b a : Bool) :
    op b u * op a v = - (op a v * op b u) := by
  apply eq_neg_of_add_eq_zero_left
  cases b <;> cases a
  · exact site_aa ann ann_anti u v
  · rw [show op false u = site ann u from rfl,show op true v = star (site ann v) from rfl,
      site_ac ann ann_star_anti, if_neg hu]
  · rw [add_comm (op true u * _),show op true u = star (site ann u) from rfl,show op false v = site ann v from rfl,
      site_ac ann ann_star_anti, if_neg (Ne.symm hu)]
  · simpa only [star_add,star_mul,star_zero,op,↓reduceIte] using
      congrArg star (site_aa ann ann_anti v u)

theorem gen_off (hx : X ∈ locAlg W) (t : ℤ) (i : Fin (l+1)) (b : Bool)
    (hi : ∀ x ∈ W, i ≠ ((x+t:ℤ):Fin (l+1))) :
    op b i * X t l = par (X t l) * op b i := by
  unfold locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨a,ha,rfl⟩ := h
    simp only [gen,atom,op_off (hi _ ha),par_op,neg_mul]
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    change op b i * (z • (1:Op (l+1))) = par (z • (1:Op (l+1))) * op b i
    rw [par_smul,par_one,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  | add x y _ _ a d =>
    simp only [Pi.add_apply,par_add,mul_add,add_mul,a,d]
  | mul x y _ _ a d =>
    simp only [Pi.mul_apply,par_mul]
    rw [← mul_assoc,a,mul_assoc,d,mul_assoc]

theorem even_comm (hl : L ∈ locAlg V) (hx : X ∈ locAlg W) (s t : ℤ)
    (he : par (X t l) = X t l)
    (hd : ∀ y ∈ V, ∀ x ∈ W, ((y+s:ℤ):Fin (l+1)) ≠ ((x+t:ℤ):Fin (l+1))) :
    X t l * L s l = L s l * X t l := by
  unfold locAlg at hl
  induction hl using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨a,ha,rfl⟩ := h
    rw [gen,atom,gen_off hx t _ _ (hd _ ha),he]
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    change X t l * (z • (1:Op (l+1))) = (z • (1:Op (l+1))) * X t l
    rw [Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  | add x y _ _ a b => simp only [Pi.add_apply,mul_add,add_mul,a,b]
  | mul x y _ _ a b =>
    simp only [Pi.mul_apply]
    rw [← mul_assoc,a,mul_assoc,b,mul_assoc]

theorem even_off (hl : L ∈ locAlg V) (hx : X ∈ locAlg W) (s t : ℤ)
    (he : par (X t l) = X t l)
    (hd : ∀ y ∈ V, ∀ x ∈ W, ((y+s:ℤ):Fin (l+1)) ≠ ((x+t:ℤ):Fin (l+1))) :
    adjD (L s l) (X t l) = 0 ∧ L s l * X t l - X t l * L s l = 0 :=
  ⟨dissip_zero (even_comm hl hx s t he hd) (even_comm (loc_star hl) hx s t he hd),
    sub_eq_zero.mpr (even_comm hl hx s t he hd).symm⟩

theorem scalar_D (hl : Scalar L) (X : Fam) : Same (D L X) 0 := by
  obtain ⟨z,h⟩ := hl
  filter_upwards [h] with l hh
  intro t
  rw [D,hh t]
  exact scalar_dissip _ _

end PriceOfLocality.Chain
