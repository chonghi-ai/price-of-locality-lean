import PriceOfLocality.D6LShape

/-! Multiplication by a nonnegative affine factor or a conjugate pair. -/
noncomputable section
namespace PriceOfLocality.Dim
open Polynomial

theorem mul_affine_deg {n : ℕ} {u p : ℝ[X]} (hu : u.natDegree ≤ 1)
    (hp : p.natDegree ≤ n) : (u*p).natDegree ≤ n+1 :=
  natDegree_mul_le.trans (by omega)

theorem luk_linear {m : ℕ} {f g : ℝ[X]} (hf : f.natDegree ≤ 1)
    (h : ∀ x ∈ band, 0 ≤ f.eval x) (hg : Luk m g) : Luk (m+1) (f*g) := by
  obtain ⟨s,t,he⟩ := linear_atom hf h
  by_cases hd : m % 2 = 0
  · obtain ⟨n,rfl⟩ : ∃ n, m = 2*n := ⟨m/2, by omega⟩
    obtain ⟨a,c,ha,hc,hg⟩ := luk_even_iff.mp hg
    apply luk_odd_iff.mpr
    refine ⟨a*C s-(1-X)*c*C t, a*C t+(1+X)*c*C s, ?_, ?_, fun x => ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_mul_C_le _ _).trans ha)
        ((natDegree_mul_C_le _ _).trans (mul_lin_deg oneSubX_deg hc)))
    · exact (natDegree_add_le _ _).trans (max_le
        ((natDegree_mul_C_le _ _).trans ha)
        ((natDegree_mul_C_le _ _).trans (mul_lin_deg oneAddX_deg hc)))
    · simp only [eval_mul, he, hg, eval_sub, eval_add, eval_one, eval_C, eval_X]
      ring
  · obtain ⟨n,rfl⟩ : ∃ n, m = 2*n+1 := ⟨m/2, by omega⟩
    obtain ⟨a,c,ha,hc,hg⟩ := luk_odd_iff.mp hg
    rw [show 2*n+1+1 = 2*(n+1) by omega]
    apply luk_even_iff.mpr
    refine ⟨(1+X)*a*C s-(1-X)*c*C t, a*C t+c*C s, ?_, Or.inr ?_, fun x => ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le
        ((natDegree_mul_C_le _ _).trans (mul_affine_deg oneAddX_deg ha))
        ((natDegree_mul_C_le _ _).trans (mul_affine_deg oneSubX_deg hc)))
    · exact Nat.lt_succ_of_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_mul_C_le _ _).trans ha) ((natDegree_mul_C_le _ _).trans hc)))
    · simp only [eval_mul, he, hg, eval_sub, eval_add, eval_one, eval_C, eval_X]
      ring

def conjQuad (x y : ℝ) : ℝ[X] := (X-C x)^2+C (y^2)

theorem eval_conjQuad (x y t : ℝ) : (conjQuad x y).eval t = (t-x)^2+y^2 := by
  simp [conjQuad]

theorem luk_quad {m : ℕ} {g : ℝ[X]} (x y : ℝ) (hg : Luk m g) :
    Luk (m+2) (conjQuad x y*g) := by
  obtain ⟨u,w,hu,he⟩ := quadratic_atom x y
  by_cases hd : m % 2 = 0
  · obtain ⟨n,rfl⟩ : ∃ n, m = 2*n := ⟨m/2, by omega⟩
    obtain ⟨a,c,ha,hc,hg⟩ := luk_even_iff.mp hg
    rw [show 2*n+2 = 2*(n+1) by omega]
    apply luk_even_iff.mpr
    refine ⟨u*a-(1-X^2)*c*C w, a*C w+u*c, ?_, Or.inr ?_, fun t => ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le (mul_affine_deg hu ha)
        ((natDegree_mul_C_le _ _).trans ?_))
      rcases hc with rfl | hc
      · simp
      · have h2 : (1-X^2 : ℝ[X]).natDegree ≤ 2 := (natDegree_sub_le _ _).trans (by simp)
        exact natDegree_mul_le.trans (by omega)
    · exact Nat.lt_succ_of_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_mul_C_le _ _).trans ha) (mul_lin_deg hu hc)))
    · simp only [eval_mul, eval_conjQuad, he, hg, eval_sub, eval_add, eval_pow,
        eval_one, eval_C, eval_X]
      ring
  · obtain ⟨n,rfl⟩ : ∃ n, m = 2*n+1 := ⟨m/2, by omega⟩
    obtain ⟨a,c,ha,hc,hg⟩ := luk_odd_iff.mp hg
    rw [show 2*n+1+2 = 2*(n+1)+1 by omega]
    apply luk_odd_iff.mpr
    refine ⟨u*a-(1-X)*c*C w, u*c+(1+X)*a*C w, ?_, ?_, fun t => ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le (mul_affine_deg hu ha)
        ((natDegree_mul_C_le _ _).trans (mul_affine_deg oneSubX_deg hc)))
    · exact (natDegree_add_le _ _).trans (max_le (mul_affine_deg hu hc)
        ((natDegree_mul_C_le _ _).trans (mul_affine_deg oneAddX_deg ha)))
    · simp only [eval_mul, eval_conjQuad, he, hg, eval_sub, eval_add, eval_one, eval_C, eval_X]
      ring

end PriceOfLocality.Dim
