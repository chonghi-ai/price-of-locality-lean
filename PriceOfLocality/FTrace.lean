import PriceOfLocality.FBase
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! Finite trace duality, positivity and the commutator term. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Matrix
variable {N : ℕ}

def ev (ρ X : Op N) : ℂ := trace (ρ * X)

theorem ev_add (ρ X Y : Op N) : ev ρ (X+Y) = ev ρ X + ev ρ Y := by
  simp [ev, mul_add]

theorem ev_sub (ρ X Y : Op N) : ev ρ (X-Y) = ev ρ X - ev ρ Y := by
  simp [ev, mul_sub]

theorem ev_smul (ρ : Op N) (z : ℂ) (X : Op N) : ev ρ (z • X) = z * ev ρ X := by
  rw [ev, Matrix.mul_smul, trace_smul, smul_eq_mul, ev]

theorem ev_sum {ι : Type} (ρ : Op N) (s : Finset ι) (X : ι → Op N) :
    ev ρ (∑ i ∈ s, X i) = ∑ i ∈ s, ev ρ (X i) := by
  simp only [ev, Finset.mul_sum, trace_sum]

theorem ev_cycle {ρ a : Op N} {r t : ℂ} (h : r • (a*ρ) = t • (ρ*a)) (X : Op N) :
    r * ev ρ (X*a) = t * ev ρ (a*X) := by
  rw [ev, ev, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← smul_eq_mul, ← trace_smul,
    ← Matrix.smul_mul, h, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc]

theorem ev_comm {ρ a : Op N} (h : a*ρ = ρ*a) (X : Op N) :
    ev ρ (X*a) = ev ρ (a*X) := by
  rw [ev, ev, ← mul_assoc, trace_mul_cycle, h, mul_assoc]

def diss (L ρ : Op N) : Op N :=
  L * ρ * star L - (1/2:ℂ) • (star L * L * ρ + ρ * (star L * L))

def adjD (L X : Op N) : Op N :=
  star L * X * L - (1/2:ℂ) • (star L * L * X + X * (star L * L))

theorem duality (ρ L X : Op N) : trace (diss L ρ * X) = ev ρ (adjD L X) := by
  simp only [diss, adjD, ev, sub_mul, add_mul, Matrix.smul_mul, Matrix.mul_smul, mul_sub,
    mul_add, trace_sub, trace_add, trace_smul]
  rw [mul_assoc L ρ, mul_assoc L, trace_mul_comm L, mul_assoc (star L * L) ρ,
    trace_mul_comm (star L * L)]
  simp only [mul_assoc, add_comm]

def total {ι : Type} [Fintype ι] (H : Op N) (j : ι → Op N) (ρ : Op N) : Op N :=
  (-Complex.I) • (H*ρ - ρ*H) + ∑ k, diss (j k) ρ

theorem stationary_test {ι : Type} [Fintype ι] {H ρ X : Op N} {j : ι → Op N}
    (hs : total H j ρ = 0) (hx : X*ρ = ρ*X) :
    ∑ k, ev ρ (adjD (j k) X) = 0 := by
  have hh : trace ((H*ρ - ρ*H)*X) = 0 := by
    rw [sub_mul, trace_sub, trace_mul_cycle ρ H X, hx, trace_mul_cycle ρ X H, sub_self]
  have ht := congrArg (fun T : Op N => trace (T*X)) hs
  simpa only [total, add_mul, Matrix.smul_mul, Finset.sum_mul, trace_add, trace_smul,
    trace_sum, hh, smul_zero, zero_add, zero_mul, trace_zero, duality] using ht

end PriceOfLocality.RingCAR
