import PriceOfLocality.C6Wick
import Mathlib.Data.ZMod.Defs

/-! Integer sites on finite rings and covariance data for Wick contractions. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Fin.CommRing
variable {N : ℕ}

def charW (d : ℤ) (x : ℝ) := wave (x*d)
def fMom (n : Fin N → ℝ) (d : ℤ) : ℂ := (N:ℂ)⁻¹ * ∑ i, (n i:ℂ)*charW d (angle i)

theorem charW_add (d e : ℤ) (x : ℝ) : charW (d+e) x = charW d x * charW e x := by
  simp [charW,mul_add,wave_add]

theorem charW_star (d : ℤ) (x : ℝ) : star (charW d x) = charW (-d) x := by
  simp [charW,wave_star]

theorem charW_zero (x : ℝ) : charW 0 x = 1 := by simp [charW,wave]

variable [NeZero N]

theorem fin_mod {a b : ℤ} (h : (a:Fin N) = (b:Fin N)) : (N:ℤ) ∣ b - a := by
  apply Int.modEq_iff_dvd.mp
  have eq := congrArg (fun i : Fin N => (i.val : ℤ)) h
  have ne : (N:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  simpa [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ ne)] using eq

theorem fin_inj {a b : ℤ} (h : (b-a).natAbs < N) (he : (a:Fin N) = (b:Fin N)) : a = b :=
  (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (fin_mod he) (by simpa using h))).symm

theorem charW_fin (i : Fin N) (d : ℤ) :
    wave (angle i * (d:Fin N).val) = charW d (angle i) := by
  have h : ((d:Fin N).val:ℝ) + N * ((d/(N:ℤ):ℤ):ℝ) = d := by
    have ne : (N:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hh : ((d:Fin N).val:ℤ) + (N:ℤ)*(d/(N:ℤ)) = d := by
      rw [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ ne),Int.emod_add_mul_ediv]
    exact_mod_cast hh
  have e (k : ℤ) : wave (angle i * N * (k:ℝ)) = 1 := by
    rw [← one_zpow k (α := ℂ),← angle_wave_period i]
    unfold wave
    rw [← Complex.exp_int_mul]
    push_cast
    congr 1
    ring
  conv_rhs => rw [charW, ← h, mul_add, wave_add, ← mul_assoc, e, mul_one]

theorem coeff_site_pair (i : Fin N) (x y : ℤ) :
    star (coeff i (x:Fin N)) * coeff i (y:Fin N) = (N:ℂ)⁻¹ * charW (y-x) (angle i) := by
  rw [coeff_cov, mul_sub, sub_eq_add_neg, wave_add, ← wave_star, charW_fin, charW_fin,
    charW_star, ← charW_add, sub_eq_add_neg]

theorem mom_site (n : Fin N → ℝ) (a b : ℤ) :
    ev (density n) (star (site ann (a:Fin N)) * site ann (b:Fin N)) = fMom n (b-a) := by
  rw [site_cov]
  simp only [fMom,mul_add,mul_neg,sub_eq_add_neg,wave_add,← wave_star,charW_fin,charW_star,
    ← charW_add]

theorem mom_one_pair (a b : ℤ) :
    fMom (N := N) (fun _ => 1) (b-a) = if (a:Fin N) = (b:Fin N) then 1 else 0 := by
  rw [← coeff_ortho]
  simp only [fMom,Complex.ofReal_one,one_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_swap,coeff_swap (b:Fin N),coeff_site_pair]

theorem mom_one (d : ℤ) :
    fMom (N := N) (fun _ => 1) d = if (d:Fin N) = 0 then 1 else 0 := by
  simpa [eq_comm] using mom_one_pair (N := N) 0 d

theorem mom_one_small {d : ℤ} (hd : d.natAbs < N) :
    fMom (N := N) (fun _ => 1) d = if d = 0 then 1 else 0 := by
  rw [mom_one]
  split
  next h =>
    rw [if_pos (fin_inj (N := N) (by simpa using hd) h)]
  next h =>
    rw [if_neg (fun e => h (by simp [e]))]

abbrev Cov := (ℤ → ℂ) × (ℤ → ℂ)
abbrev Atom := Bool × ℤ

def ringCov (n : Fin N → ℝ) : Cov := (fMom n, fMom (fun _ : Fin N => 1))

def pair (K : Cov) (a b : Atom) : ℂ :=
  if a.1 = b.1 then 0 else
    if a.1 then K.1 (b.2-a.2) else K.2 (a.2-b.2) - K.1 (a.2-b.2)

theorem op_pair (n : Fin N → ℝ) (t : ℤ) (a b : Atom) :
    ev (density n) (op a.1 ((a.2+t:ℤ):Fin N) * op b.1 ((b.2+t:ℤ):Fin N)) =
      pair (ringCov n) a b := by
  rcases a with ⟨ac,x⟩
  rcases b with ⟨bc,y⟩
  by_cases h : ac = bc
  · subst bc
    simp [pair, op_same]
  cases ac <;> cases bc
  · contradiction
  · simp only [op, pair, ringCov, Bool.false_eq_true,↓reduceIte]
    rw [eq_sub_of_add_eq (site_ac ann ann_star_anti _ _), ev_sub, mom_site n (y+t) (x+t),
      mom_one_pair y x, add_sub_add_right_eq_sub]
    simp only [Int.cast_add,add_left_inj]
    split <;> rename_i h <;> simp [ev,trace_density,h,Ne.symm]
  · simpa [op, pair, ringCov] using mom_site n (x+t) (y+t)
  · contradiction

end PriceOfLocality.Chain
