import PriceOfLocality.Q6Base

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

variable {a b ρ : Op k} {r s : ℝ}

def vacant (a ρ : Op k) := a * ρ * star a + a * star a * ρ * (a * star a)
def reset (a ρ : Op k) (r : ℝ) := ((1-r:ℝ):ℂ) • vacant a ρ + (r:ℂ) • vacant (star a) ρ

theorem vacant_valid (ha : car a) (hr : valid ρ) : valid (vacant a ρ) := by
  have sq : a * star a * (a * star a) = a * star a := by rw [← mul_assoc,ha.cube]
  constructor
  · apply (hr.1.mul_mul_conjTranspose_same a).add
    have h := hr.1.mul_mul_conjTranspose_same (a*star a)
    rwa [← Matrix.star_eq_conjTranspose,Matrix.star_mul,star_star] at h
  constructor
  · rw [vacant,trace_add,trace_mul_cycle,trace_mul_cycle (a*star a) ρ,sq,← trace_add,
      ← add_mul,add_comm,ha.2.2,one_mul,hr.2.1]
  · simp only [vacant,par_add,par_mul,ha.1,ha.starred.1,hr.2.2,neg_mul,mul_neg,neg_neg]

theorem reset_valid (ha : car a) (hr : valid ρ) (hs : r ∈ Set.Icc (0:ℝ) 1) :
    valid (reset a ρ r) := by
  have v := vacant_valid ha hr
  have w := vacant_valid ha.starred hr
  refine ⟨(v.1.smul (ps_real (sub_nonneg.mpr hs.2))).add (w.1.smul (ps_real hs.1)),?_,?_⟩
  · simp [reset,trace_smul,v.2.1,w.2.1]
  · simp only [reset,par_add,par_smul,v.2.2,w.2.2]

theorem reset_shift (ha : car a) (ρ : Op k) (r : ℝ) : shift a (reset a ρ r) r := by
  have h : a * vacant a ρ = 0 := by
    simp only [vacant,mul_add,← mul_assoc,ha.2.1,zero_mul,add_zero]
  have g : vacant (star a) ρ * a = 0 := by
    simp only [vacant,star_star,add_mul,mul_assoc,ha.2.1,mul_zero,add_zero]
  have e : a * vacant (star a) ρ = vacant a ρ * a := by
    simp only [vacant,star_star,mul_add,add_mul,← mul_assoc,ha.cube]
    have hc : a * (star a * a) = a := by rw [← mul_assoc,ha.cube]
    simp only [mul_assoc,hc,add_comm]
  rw [shift,reset,mul_add,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,h,g,e,smul_zero,smul_zero,zero_add,add_zero,Complex.ofReal_sub,
    Complex.ofReal_one,smul_comm]

theorem shift_pair {x y : Op k} {c : ℂ} (hr : shift b ρ s)
    (hx : b * x = c • (x * b)) (hy : b * y = c • (y * b)) (hc : c*c = 1) :
    shift b (x * ρ * y) s := by
  unfold shift at *
  have eq : (1-(s:ℂ)) • (x * (b * ρ) * y) = (s:ℂ) • (x * (ρ * b) * y) := by
    simpa only [Matrix.smul_mul,Matrix.mul_smul] using congrArg (fun v => x * v * y) hr
  rw [← mul_assoc,← mul_assoc,hx,Matrix.smul_mul,Matrix.smul_mul,smul_comm,mul_assoc x b,
    eq, mul_assoc x (ρ*b) y, mul_assoc ρ b y, hy, Matrix.mul_smul, Matrix.mul_smul,
    smul_comm (s:ℂ), smul_smul,hc,one_smul]
  simp only [mul_assoc]

theorem shift_vacant (hr : shift b ρ s) (h : b*a + a*b = 0) (g : b*star a + star a*b = 0) :
    shift b (vacant a ρ) s := by
  have e : b*(a*star a) = (1:ℂ) • (a*star a*b) := by
    rw [one_smul,← mul_assoc,eq_neg_of_add_eq_zero_left h,neg_mul,mul_assoc,
      eq_neg_of_add_eq_zero_left g,mul_neg,neg_neg,mul_assoc]
  have v := shift_pair (x := a) (y := star a) (c := -1) hr
    (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h)
    (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left g) (by simp)
  rw [shift,vacant,mul_add,add_mul,smul_add,smul_add]
  exact congrArg₂ (·+·) v (shift_pair hr e e (by simp))

theorem reset_preserve (hr : shift b ρ s) (h : b*a + a*b = 0)
    (g : b*star a + star a*b = 0) (r : ℝ) : shift b (reset a ρ r) s := by
  have h1 := shift_vacant hr h g
  have h2 := shift_vacant hr g (by rwa [star_star])
  unfold shift at *
  rw [reset,mul_add,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,smul_add,smul_add,smul_comm (1-(s:ℂ)),smul_comm (1-(s:ℂ)),h1,h2,
    smul_comm (s:ℂ),smul_comm (s:ℂ)]

end PriceOfLocality.Marginal
