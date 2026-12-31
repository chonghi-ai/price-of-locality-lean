import PriceOfLocality.F6Cayley
import PriceOfLocality.Trig

/-! Multiplication by (1+t²)^m clears both signs of frequency. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real ComplexConjugate
open Complex (I)
variable {m k : ℕ} {f : ℝ → ℝ}

def cayLift (m : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2*m ∧
    ∀ t : ℝ, p.eval (t:ℂ) = (((1+t^2)^m * f (2*arctan t):ℝ):ℂ)

theorem lift_mode (hk : k ≤ m) (a : ℂ) :
    cayLift m (fun x => (a*wave (k*x)).re) := by
  let L : ℂ[X] := C 1+C I*X
  let D : ℂ[X] := C 1+X^2
  have hl : L.natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp [Complex.I_ne_zero])
  have hd : D.natDegree ≤ 2 := (natDegree_add_le _ _).trans (by simp)
  let P := C a * (D^(m-k)*L^(2*k))
  have hp : P.natDegree ≤ 2*m := by
    apply (natDegree_C_mul_le _ _).trans
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add natDegree_pow_le natDegree_pow_le).trans
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ hl)).trans
    omega
  have he (t : ℝ) :
      P.eval (t:ℂ) = (((1+t^2)^m:ℝ):ℂ) * (a*wave (k*(2*arctan t))) := by
    have hel : L.eval (t:ℂ) = cayA t := by simp [L,cayA]
    have hed : D.eval (t:ℂ) = ((1+t^2:ℝ):ℂ) := by simp [D]
    rw [show P = C a * (D^(m-k)*L^(2*k)) from rfl,eval_mul,eval_C,eval_mul,
      eval_pow,hed,eval_pow,hel,wave_cay_pow,←mul_assoc _ _ (wave _),←pow_add,Nat.sub_add_cancel hk,
      Complex.ofReal_pow]
    ring
  refine ⟨C (1/2) * (P + mirror P), ?_,fun t => ?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans
      (max_le hp (natDegree_map_le.trans hp)))
  · rw [eval_mul,eval_C,eval_add,mirror_eval,Complex.add_conj,he,Complex.re_ofReal_mul]
    push_cast
    ring

theorem lift_trig (hf : Trig m f) : cayLift m f := by
  induction hf with
  | cos k hk =>
    simpa only [one_mul,wave,Complex.exp_ofReal_mul_I_re] using lift_mode hk 1
  | sin k hk =>
    have h (t : ℝ) : (-I*wave t).re = sin t := by
      simp only [neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,wave,
        Complex.exp_ofReal_mul_I_im]
    simpa only [h] using lift_mode hk (-I)
  | add _ _ ih ig =>
    obtain ⟨p,hp,hep⟩ := ih
    obtain ⟨q,hq,heq⟩ := ig
    refine ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),fun t => ?_⟩
    rw [eval_add,hep,heq,mul_add,Complex.ofReal_add]
  | scale _ a ih =>
    obtain ⟨p,hp,hep⟩ := ih
    refine ⟨C (a:ℂ)*p,(natDegree_C_mul_le _ _).trans hp,fun t => ?_⟩
    rw [eval_mul,eval_C,hep,←Complex.ofReal_mul,mul_left_comm]

theorem lift_nonnegative (hf : Trig m f) (hn : ∀ x, 0 ≤ f x) :
    ∃ q : ℂ[X], q.natDegree ≤ m ∧ ∀ t : ℝ,
      Complex.normSq (q.eval (t:ℂ)) = (1+t^2)^m * f (2*arctan t) := by
  obtain ⟨p,hp,he⟩ := lift_trig hf
  have hm : mirror p = p := mirror_fixed (by intro t; rw [he,Complex.ofReal_im])
  obtain ⟨q,hq,heq⟩ := nonnegative_square hp hm (by
    intro t
    rw [he,Complex.ofReal_re]
    exact mul_nonneg (by positivity) (hn _))
  exact ⟨q,hq,by intro t; rw [heq,he,Complex.ofReal_re]⟩

end PriceOfLocality.RingCAR
