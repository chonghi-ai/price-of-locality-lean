import PriceOfLocality.S6StepReal
import PriceOfLocality.LReplace

/-! The degree at each simultaneous input/output step grows by at most four. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set Lower Polynomial

def folded (u : ℝ) (H : Multiset ℝ) : ℝ[X] :=
  (H.map fun z => X^2+C u-C ((1+u)*z)*X).prod

def transfer (u c : ℝ) (H : Multiset ℝ) : ℝ[X] :=
  (folded u H)^2 - C c * ((folded u H).comp (-X))^2

theorem folded_cons (u z : ℝ) (H : Multiset ℝ) :
    folded u (z ::ₘ H) = (X^2+C u-C ((1+u)*z)*X)*folded u H := by
  simp [folded]

theorem folded_degree (u : ℝ) (H : Multiset ℝ) :
    (folded u H).natDegree ≤ 2*H.card := by
  induction H using Multiset.induction_on with
  | empty => simp [folded]
  | cons z H ih =>
    rw [folded_cons,Multiset.card_cons]
    apply natDegree_mul_le.trans
    have h1 : (X^2+C u-C ((1+u)*z)*X).natDegree ≤ 2 := by
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · exact (natDegree_add_le _ _).trans (by simp)
      · exact (natDegree_C_mul_le _ X).trans (by simp)
    omega

theorem transfer_degree (u c : ℝ) (H : Multiset ℝ) :
    (transfer u c H).natDegree ≤ 4*H.card := by
  have h := folded_degree u H
  have h' : ((folded u H).comp (-X)).natDegree ≤ 2*H.card :=
    natDegree_comp_le.trans (by simpa using h)
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_pow]; omega
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow]
    omega

theorem transfer_eval (u c : ℝ) (H : Multiset ℝ) (x : ℝ) :
    (transfer u c H).eval x = (folded u H).eval x ^ 2 - c * (folded u H).eval (-x) ^ 2 := by
  simp [transfer,eval_comp]

theorem transfer_zero {u c : ℝ} (hu : 0 < u) (hc : c < 1) (H : Multiset ℝ) :
    0 < (transfer u c H).eval 0 := by
  have h : 0 < (folded u H).eval 0 := by
    induction H using Multiset.induction_on with
    | empty => simp [folded]
    | cons z H ih =>
      rw [folded_cons,eval_mul]
      simpa using (mul_pos hu ih)
  rw [transfer_eval,neg_zero,sub_pos]
  exact mul_lt_of_lt_one_left (by positivity) hc

theorem folded_ratio {x u : ℝ} (hu : 0 < u) (hx : 0 < x)
    {H : Multiset ℝ} (hH : ∀ z ∈ H, 0 < z) :
    0 < (folded u H).eval (-x) ∧
    ((folded u H).eval x / (folded u H).eval (-x))^2 = realRatio H (foldArg u x) := by
  induction H using Multiset.induction_on with
  | empty => simp [folded,realRatio]
  | cons z H ih =>
    rw [Multiset.forall_mem_cons] at hH
    have hz := hH.1
    obtain ⟨hp,he⟩ := ih hH.2
    have ha (t : ℝ) : (folded u (z ::ₘ H)).eval t =
        (t^2+u-(1+u)*z*t) * (folded u H).eval t := by
      simp [folded_cons]
    rw [ha,ha,neg_sq,mul_neg,sub_neg_eq_add]
    refine ⟨by positivity, ?_⟩
    have e : (x^2+u-(1+u)*z*x)/(x^2+u+(1+u)*z*x) =
        -((z-foldArg u x)/(z+foldArg u x)) := by
      rw [foldArg]
      field_simp
      ring
    rw [mul_div_mul_comm, mul_pow, e, neg_sq, he]
    simp [realRatio]

end PriceOfLocality.Ell
