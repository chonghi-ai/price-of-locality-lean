import PriceOfLocality.D6Value

/-! The normalized dispersion has coordinate radius one. Polynomial
composition of degree n has coordinate radius at most n. -/
noncomputable section
namespace PriceOfLocality.Dim
open Real Finset RingCAR Polynomial
variable {D n m : ℕ} {μ : ℝ}

def width (D : ℕ) (μ : ℝ) : ℝ := 2*D + |μ|
def scaled (μ : ℝ) (x : Pt D) : ℝ := energy μ x / width D μ

theorem width_pos (hD : 1 ≤ D) (μ : ℝ) : 0 < width D μ := by
  have : 0 < D := hD
  unfold width
  positivity

theorem scaled_mem (hD : 1 ≤ D) (μ : ℝ) (x : Pt D) : scaled μ x ∈ band := by
  have hsum : |∑ i, cos (x i)| ≤ (D:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using (sum_le_sum (s := univ) (fun i _ => abs_cos_le_one (x i)))
  apply abs_le.mp
  rw [scaled,abs_div,abs_of_pos (width_pos hD μ),div_le_iff₀ (width_pos hD μ),one_mul]
  unfold energy width
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact add_le_add_left (by gcongr) _

theorem coord_wave (i : Fin D) {k l r : ℤ} (hl : l ≤ min 0 k) (hr : max 0 k ≤ r) :
    Box l r (fun x : Pt D => wave (x i*k)) := by
  classical
  let b : Freq D := fun j => if i = j then k else 0
  have hk : ∀ j, l ≤ b j ∧ b j ≤ r := by
    intro j
    unfold b
    split <;> omega
  have he (x : Pt D) : phase b x = x i * k := by
    simp [phase,b,mul_ite]
  simpa only [he] using Box.mono b hk

theorem coord_cos (i : Fin D) :
    Box (-1) 1 (fun x : Pt D => ((2 * cos (x i) : ℝ) : ℂ)) := by
  have hp := coord_wave (k:=1) (l:=-1) (r:=1) i (by norm_num) (by norm_num)
  have hn := coord_wave (k:=-1) (l:=-1) (r:=1) i (by norm_num) (by norm_num)
  simpa only [Int.cast_one,Int.cast_neg,mul_one,mul_neg,← wave_star,wave_sum] using hp.add hn

theorem scaled_box (μ s : ℝ) :
    Box (-1) 1 (fun x : Pt D => ((s * scaled μ x : ℝ) : ℂ)) := by
  have hb := (Box.sum univ (fun (i : Fin D) x => ((2*cos (x i) : ℝ) : ℂ))
    (fun i _ => coord_cos i)).add (Box.const (-μ) (by norm_num) (by norm_num))
  convert hb.scale ((s:ℂ)/(width D μ:ℂ)) using 1
  funext x
  simp only [scaled,energy,mul_sum,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_sub,Complex.ofReal_sum]
  ring

theorem Box.pow_center {f : Pt D → ℂ} (hf : Box (-1) 1 f) (n : ℕ) :
    Box (-(n:ℤ)) n (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, neg_zero]
    exact Box.const _ le_rfl le_rfl
  | succ n ih =>
    simp only [pow_succ]
    exact (ih.mul hf).widen (by omega) (by omega)

theorem poly_box (μ s : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    Box (-(n:ℤ)) n (fun x : Pt D => ((p.eval (s*scaled μ x) : ℝ) : ℂ)) := by
  simp only [eval_eq_sum_range' (show p.natDegree < n+1 by omega),Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow]
  apply Box.sum
  intro i hi
  have hi' := mem_range.mp hi
  have hf := ((scaled_box (D:=D) μ s).pow_center i).scale (p.coeff i)
  push_cast at hf
  exact hf.widen (by omega) (by omega)

theorem poly_square (μ s : ℝ) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    Rate (2*n) 1 (fun x : Pt D => (p.eval (s*scaled μ x))^2) := by
  simpa only [Complex.normSq_ofReal,sq] using
    (Rate.single (m:=2*n) (poly_box (D:=D) μ s hp) (by omega))

end PriceOfLocality.Dim
