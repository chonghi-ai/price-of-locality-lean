import PriceOfLocality.D6Factors
import PriceOfLocality.D6Lukacs

/-! Equations (7.3)–(7.6). The side factors already live in [0,1]; shifting
the polynomial factor before multiplying has the same effect as shifting
the entire product. The bounds below also record the unshifted supports. -/
noncomputable section
namespace PriceOfLocality.Dim
open Polynomial
variable {D n m : ℕ} {s : ℝ} {p : ℝ[X]}

theorem side_poly_box (μ s σ : ℝ) (i : Option (Fin D)) (hp : p.natDegree ≤ n) :
    Box (-(n:ℤ)) (n+1) (fun x =>
      side μ σ i x * ((p.eval (s * scaled μ x) : ℝ) : ℂ)) :=
  ((side_box μ σ i).mul (poly_box μ s hp)).widen (by omega) (by omega)

theorem sides_poly_box (μ s : ℝ) (i j : Option (Fin D)) (hp : p = 0 ∨ p.natDegree < n) :
    Box (-(n:ℤ)+1) (n+1) (fun x =>
      side μ (-s) i x * (side μ s j x * ((p.eval (s * scaled μ x) : ℝ) : ℂ))) := by
  rcases hp with rfl | hp
  · simpa using (Box.zero (D:=D) (l:=-(n:ℤ)+1) (u:=n+1))
  · exact ((side_box μ (-s) i).mul (side_poly_box μ s s j
      (show p.natDegree ≤ n-1 by omega))).widen (by omega) (by omega)

theorem LukEven.rate (h : LukEven n p) (hD : 1 ≤ D) (μ : ℝ) (hs : |s| = 1) :
    Rate (2*n) (1+(D+1)^2) (fun x : Pt D => p.eval (s*scaled μ x)) := by
  obtain ⟨a,c,ha,hc,he⟩ := h
  have hr := poly_square (D:=D) μ s ha
  rcases hc with rfl | hc
  · simp only [he,eval_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,add_zero]
    exact hr.mono le_rfl (by omega)
  · have h1 := side_rate hD μ (show |-s| = 1 by rw [abs_neg,hs])
    have h2 := side_rate hD μ hs
    have h3 := poly_square (D:=D) μ s (show c.natDegree ≤ n-1 by omega)
    have hc' := h1.mul (h2.mul h3)
    rw [show 1+(1+2*(n-1))=2*n by omega, Nat.mul_one, ← sq] at hc'
    convert hr.add hc' using 1
    funext x
    rw [he]
    ring

theorem LukOdd.rate (h : LukOdd n p) (hD : 1 ≤ D) (μ : ℝ) (hs : |s| = 1) :
    Rate (2*n+1) (2*(D+1)) (fun x : Pt D => p.eval (s*scaled μ x)) := by
  obtain ⟨a,c,ha,hc,he⟩ := h
  have h1 := (side_rate hD μ hs).mul (poly_square μ s ha)
  have h2 := (side_rate hD μ (show |-s| = 1 by rw [abs_neg,hs])).mul (poly_square μ s hc)
  have hr := h1.add h2
  rw [Nat.add_comm 1 (2*n), Nat.mul_one, ← two_mul] at hr
  convert hr using 1
  funext x
  rw [he]
  ring

theorem poly_rate (hp : p.natDegree ≤ m) (h : ∀ x ∈ band, 0 ≤ p.eval x)
    (hD : 1 ≤ D) (μ : ℝ) (hs : |s| = 1) :
    Rate m (1+(D+1)^2) (fun x : Pt D => p.eval (s*scaled μ x)) := by
  have hl := lukacs hp h
  by_cases hm : m % 2 = 0
  · obtain ⟨n,rfl⟩ : ∃ n, m = 2*n := ⟨m/2,by omega⟩
    exact (luk_even_iff.mp hl).rate hD μ hs
  · obtain ⟨n,rfl⟩ : ∃ n, m = 2*n+1 := ⟨m/2,by omega⟩
    exact ((luk_odd_iff.mp hl).rate hD μ hs).mono le_rfl (by nlinarith)

end PriceOfLocality.Dim
