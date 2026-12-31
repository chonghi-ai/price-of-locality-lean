import PriceOfLocality.F6Pair

/-! Shift the Laurent polynomial p(z+z⁻¹) by d sites.
The resulting amplitude uses the window [0,2d], or [−d,d] when centered. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real Finset Fin.NatCast
variable {d : ℕ} {p : ℝ[X]}

def shifted (d : ℕ) (p : ℝ[X]) : ℂ[X] :=
  ∑ k ∈ range (d+1), C (p.coeff k : ℂ) * ((X^2+1)^k * X^(d-k))

def window (d : ℕ) (p : ℝ[X]) (j : Fin (2*d+1)) := (shifted d p).coeff j.val

theorem shifted_degree (d : ℕ) (p : ℝ[X]) : (shifted d p).natDegree ≤ 2*d := by
  have h₂ : (X^2+1:ℂ[X]).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (by simp)
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have h := mem_range.mp hk
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_pow_le natDegree_pow_le).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ natDegree_X.le)).trans
  omega

theorem window_ampl (hp : p.natDegree ≤ d) (t : ℝ) :
    ampl (window d p) t = wave t ^ d * ((p.eval (2*cos t):ℝ) : ℂ) := by
  have hw : wave t ^ 2 + 1 = wave t * ((2*cos t:ℝ):ℂ) := by
    rw [←wave_sum, mul_add,←pow_two,mul_comm (wave t) (star _),wave_norm]
  unfold window
  rw [ampl_eq_eval (shifted_degree d p),shifted,eval_finset_sum,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp),Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
  have he : wave t ^ d = wave t ^ k * wave t ^ (d-k) :=
    by rw [←pow_add,add_tsub_cancel_of_le h]
  rw [eval_mul,eval_C,eval_mul,eval_pow,eval_add,eval_pow,eval_X,eval_one,
    eval_pow,eval_X,hw,mul_pow,Complex.ofReal_mul (p.coeff k),Complex.ofReal_pow,he]
  ring

theorem window_rate (hp : p.natDegree ≤ d) (t : ℝ) :
    linRate (window d p) t = p.eval (2*cos t) ^ 2 := by
  have h : Complex.normSq (wave t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,wave,Complex.norm_exp_ofReal_mul_I,one_pow]
  rw [linRate,window_ampl hp,map_mul,map_pow,h,one_pow,one_mul,Complex.normSq_ofReal,pow_two]

variable {N : ℕ} [NeZero N]

def specJump (p : ℝ[X]) (x : Fin N) :=
  mix coeff (fun i => ((p.eval (2*cos (angle i)):ℝ):ℂ) • ann i) x

theorem centered_lin (hp : p.natDegree ≤ d) (x : Fin N) :
    lin (window d p) (x - (d:Fin N)) = specJump p x := by
  rw [lin_fourier,specJump,mix,mix]
  apply sum_congr rfl
  intro i _
  have he := coeff_shift i (x - (d:Fin N)) d
  rw [sub_add_cancel,wave_pow] at he
  rw [window_ampl hp,smul_smul,←mul_assoc,←he,smul_smul]

theorem centered_local (hp : p.natDegree ≤ d) (x : Fin N) :
    specJump p x ∈ arcAlg (2*d) (x - (d:Fin N)) ∧
    star (specJump p x) ∈ arcAlg (2*d) (x - (d:Fin N)) := by
  rw [←centered_lin hp]
  exact lin_local _ _

end PriceOfLocality.RingCAR
