import PriceOfLocality.F6Modes

/-! Inverse Cayley substitution, homogenized at the prescribed degree m.
No lower bound on the actual degree of q is needed. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real Finset
open Complex (I)
variable {m : ℕ} {f : ℝ → ℝ}

def cayU : ℂ[X] := C (1/(2*I))*(X-C 1)
def cayV : ℂ[X] := C (1/2)*(X+C 1)

theorem cayU_eval (t : ℝ) : cayU.eval (wave (2*arctan t)) * cayB t = (t:ℂ) := by
  rw [cayU,eval_mul,eval_C,eval_sub,eval_X,eval_C,mul_assoc,sub_mul,one_mul,wave_cay,
    cayA,cayB]
  have h := Complex.I_ne_zero
  field_simp
  ring

theorem cayV_eval (t : ℝ) : cayV.eval (wave (2*arctan t)) * cayB t = 1 := by
  rw [cayV,eval_mul,eval_C,eval_add,eval_X,eval_C,mul_assoc,add_mul,one_mul,wave_cay,
    cayA,cayB]
  ring

def restore (m : ℕ) (q : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ range (m+1), C (q.coeff k) * (cayU^k * cayV^(m-k))

theorem restore_degree (m : ℕ) (q : ℂ[X]) : (restore m q).natDegree ≤ m := by
  have hu : cayU.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
  have hv : cayV.natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have h := mem_range.mp hk
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_pow_le natDegree_pow_le).trans
  apply (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hv)).trans
  omega

theorem restore_eval {q : ℂ[X]} (hq : q.natDegree ≤ m) (t : ℝ) :
    (restore m q).eval (wave (2*arctan t)) * cayB t ^ m = q.eval (t:ℂ) := by
  rw [restore,eval_finset_sum,sum_mul,eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  have hb : cayB t ^ m = cayB t ^ k * cayB t ^ (m-k) :=
    by rw [←pow_add,add_tsub_cancel_of_le h]
  rw [eval_mul,eval_C,eval_mul,eval_pow,eval_pow,hb,mul_assoc,mul_mul_mul_comm
    (_^k) (_^(m-k)),←mul_pow,←mul_pow,cayU_eval,cayV_eval,one_pow,mul_one]

theorem circle_square (hf : Trig m f) (hn : ∀ x, 0 ≤ f x) :
    ∃ P : ℂ[X], P.natDegree ≤ m ∧
      ∀ t, Complex.normSq (P.eval (wave (2*arctan t))) = f (2*arctan t) := by
  obtain ⟨q,hq,heq⟩ := lift_nonnegative hf hn
  refine ⟨restore m q,restore_degree m q,fun t => ?_⟩
  have h := congrArg Complex.normSq (restore_eval hq t)
  rw [map_mul,map_pow,cayB_norm,heq,mul_comm _ (f _)] at h
  exact mul_right_cancel₀ (by positivity) h

end PriceOfLocality.RingCAR
