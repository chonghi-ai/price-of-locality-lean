import PriceOfLocality.EllTheta

/-! Bilateral theta sums and the even sublattice in the plane. -/
noncomputable section
namespace PriceOfLocality.Ell
open Set

def thetaTerm (q : ℝ) (n : ℤ) : ℝ := q^(n.natAbs^2)

def thetaSign (n : ℤ) : ℝ := (-1:ℝ)^n.natAbs

theorem theta3_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (thetaTerm q) (theta3 q) := by
  have h := (theta_series hq).1.hasSum
  have a := (hasSum_nat_add_iff (f := fun i : ℕ => q^(i^2)) 1).mp h
  have b := (HasSum.int_rec a h)
  rw [Finset.sum_range_one,show (0:ℕ)^2=0 by decide,pow_zero,add_right_comm,←two_mul,
    add_comm] at b
  apply b.congr_fun
  intro i
  cases i <;> rfl

theorem theta4_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n => thetaSign n * thetaTerm q n) (theta4 q) := by
  have h := (theta_series hq).2.1.hasSum
  have a := (hasSum_nat_add_iff (f := fun i : ℕ => (-1:ℝ)^i * q^(i^2)) 1).mp h
  have b := (HasSum.int_rec a h)
  rw [Finset.sum_range_one,show (0:ℕ)^2=0 by decide,pow_zero,pow_zero,one_mul,
    add_right_comm,←two_mul,add_comm] at b
  apply b.congr_fun
  intro i
  cases i <;> rfl

theorem theta_sum_mul {f g : ℤ → ℝ} {a b : ℝ}
    (h : HasSum f a) (k : HasSum g b) :
    HasSum (fun p : ℤ × ℤ => f p.1 * g p.2) (a*b) :=
  h.mul k (h.summable.norm.mul_norm k.summable.norm).of_norm

def thetaDiag (p : ℤ × ℤ) : ℤ × ℤ := (p.1+p.2,p.1-p.2)

theorem thetaDiag_inj : Function.Injective thetaDiag := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp only [thetaDiag, Prod.mk.injEq] at h ⊢
  omega

theorem thetaDiag_external (i j : ℤ) (h : (i,j) ∉ range thetaDiag) :
    thetaSign i = -thetaSign j := by
  have a : i % 2 ≠ j % 2 := by
    intro he
    apply h
    exact ⟨((i+j)/2,(i-j)/2),Prod.ext (by change (i+j)/2+(i-j)/2=i; omega)
      (by change (i+j)/2-(i-j)/2=j; omega)⟩
  unfold thetaSign
  rcases Nat.even_or_odd i.natAbs with hi|hi
  · rw [hi.neg_one_pow,(show Odd j.natAbs from Nat.odd_iff.mpr (by
      rw [Nat.even_iff] at hi; omega)).neg_one_pow,neg_neg]
  · rw [hi.neg_one_pow,(show Even j.natAbs from Nat.even_iff.mpr (by
      rw [Nat.odd_iff] at hi; omega)).neg_one_pow]

theorem thetaSign_sum (i j : ℤ) :
    thetaSign (i+j) = thetaSign i * thetaSign j := by
  unfold thetaSign
  rw [←pow_add]
  rcases Nat.even_or_odd (i+j).natAbs with h|h
  · rw [h.neg_one_pow,(show Even (i.natAbs+j.natAbs) from Nat.even_iff.mpr (by
      rw [Nat.even_iff] at h; omega)).neg_one_pow]
  · rw [h.neg_one_pow,(show Odd (i.natAbs+j.natAbs) from Nat.odd_iff.mpr (by
      rw [Nat.odd_iff] at h; omega)).neg_one_pow]

theorem thetaSign_sub (i j : ℤ) :
    thetaSign (i-j) = thetaSign i * thetaSign j := by
  rw [sub_eq_add_neg,thetaSign_sum]
  simp [thetaSign]

theorem thetaSign_sq (i : ℤ) : thetaSign i ^ 2 = 1 := by
  unfold thetaSign
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem thetaTerm_pair (q : ℝ) (i j : ℤ) :
    thetaTerm q (i+j) * thetaTerm q (i-j) = thetaTerm (q^2) i * thetaTerm (q^2) j := by
  unfold thetaTerm
  rw [←pow_add,←pow_add,←pow_mul]
  congr 1
  apply Int.ofNat_inj.mp
  push_cast
  simp only [sq_abs]
  ring

end PriceOfLocality.Ell
