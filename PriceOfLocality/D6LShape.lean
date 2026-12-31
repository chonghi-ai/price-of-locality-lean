import PriceOfLocality.LSquareEven

/-! Degree-indexed real interval decompositions, including the zero polynomial. -/
noncomputable section
namespace PriceOfLocality.Dim
open Polynomial Real

def LukEven (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ a c : ℝ[X], a.natDegree ≤ n ∧ (c = 0 ∨ c.natDegree < n) ∧
    ∀ t : ℝ, p.eval t = (a.eval t)^2 + (1 - t^2) * (c.eval t)^2

def LukOdd (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ a c : ℝ[X], a.natDegree ≤ n ∧ c.natDegree ≤ n ∧
    ∀ t : ℝ, p.eval t = (1+t)*(a.eval t)^2 + (1-t)*(c.eval t)^2

def Luk (m : ℕ) (p : ℝ[X]) : Prop :=
  if m % 2 = 0 then LukEven (m/2) p else LukOdd (m/2) p

theorem luk_even_iff {n : ℕ} {p : ℝ[X]} : Luk (2*n) p ↔ LukEven n p := by
  rw [Luk, if_pos (by omega), show 2*n/2=n by omega]

theorem luk_odd_iff {n : ℕ} {p : ℝ[X]} : Luk (2*n+1) p ↔ LukOdd n p := by
  rw [Luk, if_neg (by omega), show (2*n+1)/2=n by omega]

theorem oneSubX_deg : (1-X : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

theorem oneAddX_deg : (1+X : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (by simp)

theorem mul_lin_deg {n : ℕ} {u c : ℝ[X]} (hu : u.natDegree ≤ 1)
    (hc : c = 0 ∨ c.natDegree < n) : (u*c).natDegree ≤ n := by
  rcases hc with rfl | hc
  · simp
  · exact natDegree_mul_le.trans (by omega)

theorem linear_atom {f : ℝ[X]} (hf : f.natDegree ≤ 1)
    (h : ∀ x ∈ band, 0 ≤ f.eval x) :
    ∃ a c : ℝ, ∀ t : ℝ, f.eval t = (1+t)*a^2 + (1-t)*c^2 := by
  refine ⟨√(f.eval 1/2), √(f.eval (-1)/2), fun t => ?_⟩
  rw [sq_sqrt (div_nonneg (h 1 (by norm_num [band])) (by norm_num)),
    sq_sqrt (div_nonneg (h (-1) (by norm_num [band])) (by norm_num))]
  simp only [eval_eq_sum_range' (show f.natDegree < 2 by omega),
    Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem quadratic_atom (x y : ℝ) :
    ∃ (u : ℝ[X]) (w : ℝ), u.natDegree ≤ 1 ∧
      ∀ t : ℝ, (t-x)^2+y^2 = (u.eval t)^2 + (1-t^2)*w^2 := by
  let a := √((1-x)^2+y^2)
  let b := √((1+x)^2+y^2)
  have ha : a^2 = (1-x)^2+y^2 := sq_sqrt (by positivity)
  have hb : b^2 = (1+x)^2+y^2 := sq_sqrt (by positivity)
  have hl : 1-x ≤ a := le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
  have hr : 1+x ≤ b := le_sqrt_of_sq_le (by nlinarith [sq_nonneg y])
  have hab : 0 ≤ ((a+b)/2)^2-1 := by
    nlinarith [show 1 ≤ (a+b)/2 by linarith]
  refine ⟨C ((a+b)/2)*X + C ((a-b)/2), √(((a+b)/2)^2-1), ?_, fun t => ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  · rw [sq_sqrt hab, eval_add, eval_mul, eval_C, eval_X, eval_C]
    linear_combination -((1+t)/2)*ha - ((1-t)/2)*hb

end PriceOfLocality.Dim
