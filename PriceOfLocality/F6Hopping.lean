import PriceOfLocality.F6Window

/-! The centered mode formula is the smearing by p(H₁)δₓ for the
nearest-neighbour one-particle hopping operator. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Polynomial Real Finset Fin.NatCast

variable {N : ℕ} [NeZero N]

def hopOne : Module.End ℝ (Fin N → ℝ) where
  toFun f y := f (y-1)+f (y+1)
  map_add' f g := by ext; simp; ring
  map_smul' a f := by ext; simp; ring

def point (x : Fin N) (y : Fin N) : ℝ := if y = x then 1 else 0

def smear (f : Fin N → ℝ) : Op N := ∑ y, (f y:ℂ) • site ann y

theorem hop_point (x : Fin N) : hopOne (point x) = point (x+1)+point (x-1) := by
  ext y
  change point x (y-1) + point x (y+1) = point (x+1) y + point (x-1) y
  simp only [point, sub_eq_iff_eq_add,eq_sub_iff_add_eq]

omit [NeZero N] in
theorem smear_add (f g : Fin N → ℝ) : smear (f+g) = smear f + smear g := by
  simp [smear,add_smul,sum_add_distrib]

theorem coeff_back (i x : Fin N) :
    coeff i (x-1) = coeff i x * star (wave (angle i)) := by
  have h := coeff_shift i (x-1) 1
  simp only [Nat.cast_one,sub_add_cancel,mul_one] at h
  rw [h,mul_assoc,mul_comm (wave _),wave_norm,mul_one]

theorem spec_succ (p : ℝ[X]) (x : Fin N) :
    specJump (p*X) x = specJump p (x+1) + specJump p (x-1) := by
  simp only [specJump,mix,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : coeff i (x+1) = coeff i x * wave (angle i) := by simpa using coeff_shift i x 1
  rw [h,coeff_back,eval_mul,eval_X,Complex.ofReal_mul,←wave_sum,
    smul_smul,smul_smul,smul_smul,←add_smul]
  congr 1
  ring

theorem smear_spec (p : ℝ[X]) (x : Fin N) :
    smear ((aeval hopOne p) (point x)) = specJump p x := by
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    rw [aeval_C,Module.algebraMap_end_apply]
    have h : smear (a • point x) = (a:ℂ) • site ann x := by
      simp [smear,point,mul_ite,ite_smul]
    rw [h,site,specJump,mix,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [eval_C,smul_comm]
  | add p q ih ig =>
    rw [map_add,LinearMap.add_apply,smear_add,ih,ig]
    simp only [specJump,mix,eval_add,Complex.ofReal_add,add_smul,smul_add,sum_add_distrib]
  | monomial j a ih =>
    rw [pow_succ,←mul_assoc,map_mul,Module.End.mul_apply,aeval_X,hop_point,
      map_add,smear_add,ih,ih,spec_succ]

theorem hopping_support {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (x : Fin N) :
    smear ((aeval hopOne p) (point x)) ∈ arcAlg (2*d) (x-(d:Fin N)) ∧
    star (smear ((aeval hopOne p) (point x))) ∈ arcAlg (2*d) (x-(d:Fin N)) := by
  rw [smear_spec]
  exact centered_local hp x

end PriceOfLocality.RingCAR
