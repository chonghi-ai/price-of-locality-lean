import PriceOfLocality.C6Rational
import PriceOfLocality.F6Fejer

/-! Passing from a pole-free rational symbol to strictly positive rates and
then to one annihilation and one creation amplitude. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real Polynomial Finset

variable {m : ℕ} {n : ℝ → ℝ}

theorem trig_mixed_ampl (u v : Fin (m+1) → ℂ) :
    Trig m (fun x => (star (ampl u x) * ampl v x).re) := by
  simp only [ampl,star_sum,star_mul,sum_mul,mul_sum,Complex.re_sum]
  apply trig_finite
  intro i
  apply trig_finite
  intro j
  convert trig_difference (star (u j)*v i) j i using 1
  funext x
  congr 1
  ring

theorem trig_product_eval {A B : ℂ[X]} (ha : A.natDegree ≤ m) (hb : B.natDegree ≤ m) :
    Trig m (fun x => (star (B.eval (wave x)) * A.eval (wave x)).re) := by
  simpa only [ampl_eq_eval hb,ampl_eq_eval ha] using
    trig_mixed_ampl (m:=m) (fun j => B.coeff j.val) (fun j => A.coeff j.val)

theorem trig_norm_eval {B : ℂ[X]} (hb : B.natDegree ≤ m) :
    Trig m (fun x => Complex.normSq (B.eval (wave x))) := by
  convert lin_trig (m:=m) (fun j => B.coeff j.val) using 1
  funext x
  rw [linRate,ampl_eq_eval hb]

theorem positive_rates (hn : interior n) (hr : RationalOnCircle n) :
    ∃ (m : ℕ) (g l : ℝ → ℝ), Trig m g ∧ Trig m l ∧
      ∀ x, 0 < g x ∧ 0 < l x ∧ n x * (l x + g x) = g x := by
  obtain ⟨A,B,h⟩ := hr
  let m := max A.natDegree B.natDegree
  have ha : A.natDegree ≤ m := le_max_left _ _
  have hb : B.natDegree ≤ m := le_max_right _ _
  let g : ℝ → ℝ := fun x => (star (B.eval (wave x)) * A.eval (wave x)).re
  let q : ℝ → ℝ := fun x => Complex.normSq (B.eval (wave x))
  have hg : Trig m g := trig_product_eval ha hb
  have hq : Trig m q := trig_norm_eval hb
  refine ⟨m,g,fun x => q x-g x,hg,?_,?_⟩
  · simpa only [neg_one_mul,sub_eq_add_neg] using hq.add (hg.scale (-1))
  · intro x
    have hpos : 0 < q x := Complex.normSq_pos.mpr (h x).1
    have e : g x = n x*q x := by
      unfold g q
      rw [(h x).2,mul_left_comm,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
        ← Complex.ofReal_mul,Complex.ofReal_re]
    refine ⟨e.symm ▸ mul_pos (hn.2.2 x).1 hpos,?_,?_⟩
    · dsimp only
      rw [e,← one_sub_mul]
      exact mul_pos (sub_pos.mpr (hn.2.2 x).2) hpos
    · rw [sub_add_cancel,e]

theorem factor_rates {g l : ℝ → ℝ} (hg : Trig m g) (hl : Trig m l)
    (h : ∀ x, 0 < g x ∧ 0 < l x ∧ n x * (l x + g x) = g x) :
    ∃ u v : Fin (m+1) → ℂ, (∀ x, linRate u x = l x) ∧ (∀ x, linRate v x = g x) ∧
      (∀ x, 0 < linRate u x) ∧ (∀ x, 0 < linRate v x) ∧
      ∀ x, n x * (linRate u x + linRate v x) = linRate v x := by
  obtain ⟨u,hu⟩ := fejer_riesz hl (fun x => (h x).2.1.le)
  obtain ⟨v,hv⟩ := fejer_riesz hg (fun x => (h x).1.le)
  refine ⟨u,v,hu,hv,?_,?_,?_⟩
  · exact fun x => (h x).2.1.trans_eq (hu x).symm
  · exact fun x => (h x).1.trans_eq (hv x).symm
  · intro x
    rw [hu,hv]
    exact (h x).2.2

end PriceOfLocality.Chain
