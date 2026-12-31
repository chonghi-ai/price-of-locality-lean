import PriceOfLocality.C6Faith
import PriceOfLocality.EVanish

/-! Chain amplitudes with the two opposite phases.  Interpolation in the
window transfers the entire two trigonometric polynomials at once. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Fin.CommRing

variable {W : Set ℤ} {X Y L : Fam} {n : ℝ → ℝ} {m : ℕ}

theorem loc_sub (hx : X ∈ locAlg W) (hy : Y ∈ locAlg W) : X-Y ∈ locAlg W := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ Y]
  exact (locAlg W).add_mem hx ((locAlg W).smul_mem hy _)

theorem loc_sum {ι : Type} {A : ι → Fam} {s : Finset ι}
    (h : ∀ i ∈ s, A i ∈ locAlg W) : ∑ i ∈ s, A i ∈ locAlg W := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact (locAlg _).zero_mem
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (locAlg _).add_mem (h i (mem_insert_self ..))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

def diff (a L : Fam) : Fam := a*L - twist L*a

def delta (m : ℕ) (L : Fam) (x : ℝ) : Fam :=
  ∑ j : Fin (m+1), wave (-x*j.val) • diff (c j.val) L

def delta' (m : ℕ) (L : Fam) (x : ℝ) : Fam :=
  ∑ j : Fin (m+1), wave (x*j.val) • diff (star (c j.val)) L

def G (m : ℕ) (n : ℝ → ℝ) (L : Fam) (x : ℝ) : ℝ :=
  (omega (dataK n) (star (delta m L x)*delta m L x)).re

def Λ (m : ℕ) (n : ℝ → ℝ) (L : Fam) (x : ℝ) : ℝ :=
  (omega (dataK n) (star (delta' m L x)*delta' m L x)).re

theorem loc_diff (hx : X ∈ locAlg W) (hl : L ∈ locAlg W) : diff X L ∈ locAlg W :=
  loc_sub ((locAlg W).mul_mem hx hl) ((locAlg W).mul_mem (loc_twist hl) hx)

theorem c_win (j : Fin (m+1)) : c j.val ∈ locAlg (win m) :=
  gen_mem (by change 0 ≤ (j.val:ℤ) ∧ (j.val:ℤ) ≤ m; omega)

theorem loc_delta (hl : L ∈ locAlg (win m)) (x : ℝ) : delta m L x ∈ locAlg (win m) :=
  loc_sum fun j _ => (locAlg _).smul_mem (loc_diff (c_win j) hl) _

theorem loc_delta' (hl : L ∈ locAlg (win m)) (x : ℝ) : delta' m L x ∈ locAlg (win m) :=
  loc_sum fun j _ => (locAlg _).smul_mem (loc_diff (loc_star (c_win j)) hl) _

theorem c_eval (a t : ℤ) (l : ℕ) :
    c a t l = site ann ((t:Fin (l+1)) + (a:Fin (l+1))) := by
  simp [c,gen,atom,op,add_comm]

theorem delta_eval (m : ℕ) (L : Fam) (x : ℝ) (t : ℤ) (l : ℕ) :
    delta m L x t l = amp (gainVec m (t:Fin (l+1)) (L t l)) (-x) := by
  simp only [delta,sum_apply,Pi.smul_apply,diff,Pi.sub_apply,Pi.mul_apply,c_eval,
    Int.cast_natCast,twist,amp,gainVec,RingCAR.deriv]

theorem delta'_eval (m : ℕ) (L : Fam) (x : ℝ) (t : ℤ) (l : ℕ) :
    delta' m L x t l = amp (lossVec m (t:Fin (l+1)) (L t l)) x := by
  simp only [delta',sum_apply,Pi.smul_apply,diff,Pi.sub_apply,Pi.mul_apply,Pi.star_apply,
    c_eval,Int.cast_natCast,twist,amp,lossVec,RingCAR.deriv]

theorem match_rates (hn : symbol n) (hl : L ∈ locAlg (win m)) :
    ∀ᶠ q in large, ∀ t : ℤ, gain m (corr n q) (t:Fin (q.2+1)) (L t q.2) = G m n L ∧
      loss m (corr n q) (t:Fin (q.2+1)) (L t q.2) = Λ m n L := by
  filter_upwards [exact_band hn m] with q hq
  intro t
  have H {A : Fam} (ha : A ∈ locAlg (win m)) :
      square (density (corr n q)) (A t q.2) = (omega (dataK n) (star A * A)).re := by
    exact congrArg Complex.re (agree_local (symbol_available hn)
      (fun _ hx _ hy => hq _ (win_diam m _ hx _ hy)) ((locAlg _).mul_mem (loc_star ha) ha) t)
  constructor
  · funext x
    rw [gain,← delta_eval]
    exact H (loc_delta hl x)
  · funext x
    rw [loss,← delta'_eval]
    exact H (loc_delta' hl x)

theorem chain_rates (hn : symbol n) (hl : L ∈ locAlg (win m)) :
    Trig m (G m n L) ∧ Trig m (Λ m n L) ∧ (∀ x, 0 ≤ G m n L x) ∧ (∀ x, 0 ≤ Λ m n L x) := by
  obtain ⟨q,hq⟩ := exists_large (match_rates hn hl)
  refine ⟨?_,?_,fun x => (symbol_positive hn (loc_le _ (loc_delta hl x))).1,
    fun x => (symbol_positive hn (loc_le _ (loc_delta' hl x))).1⟩
  · rw [← (hq 0).1]
    exact trig_square_neg _ _
  · rw [← (hq 0).2]
    exact trig_square _ _

theorem vanish_scalar (hn : interior n) (hl : L ∈ locAlg (win m))
    (hg : ∀ x, G m n L x = 0) (hd : ∀ x, Λ m n L x = 0) : Scalar L := by
  obtain ⟨q,hq,hp,hr⟩ := exists_large ((match_rates hn.symb hl).and (hn.corr_pos.and (ring_large m)))
  obtain ⟨z,hz⟩ := zero_rates_scalar hp (eval_local hl 0 q.2)
    (by rw [(hq 0).1];exact hg) (by rw [(hq 0).2];exact hd)
  exact ⟨z,(same_iff (win_diam m) hl ((locAlg _).smul_mem (locAlg _).one_mem z) hr 0).mpr hz⟩

end PriceOfLocality.Chain
