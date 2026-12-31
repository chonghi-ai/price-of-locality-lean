import PriceOfLocality.ERate
import PriceOfLocality.FLocal
import PriceOfLocality.FDFTArc
import PriceOfLocality.FTrig
import PriceOfLocality.FBlock

/-! Lemma 3.1. The same two rates work for the whole circle; only the equality
testing the generator uses a discrete momentum. The parity twist agrees with
the signed derivatives on homogeneous jumps. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Fin.NatCast
variable {N m : ℕ} [NeZero N]

def gainVec (m : ℕ) (x₀ : Fin N) (L : Op N) (j : Fin (m+1)) : Op N :=
  deriv (site ann (x₀ + (j.val : Fin N))) L

def lossVec (m : ℕ) (x₀ : Fin N) (L : Op N) (j : Fin (m+1)) : Op N :=
  deriv (star (site ann (x₀ + (j.val : Fin N)))) L

def gain (m : ℕ) (n : Fin N → ℝ) (x₀ : Fin N) (L : Op N) (x : ℝ) : ℝ :=
  square (density n) (amp (gainVec m x₀ L) (-x))

def loss (m : ℕ) (n : Fin N → ℝ) (x₀ : Fin N) (L : Op N) (x : ℝ) : ℝ :=
  square (density n) (amp (lossVec m x₀ L) x)

theorem arc_derivatives (hm : m < N) {x₀ : Fin N} {L : Op N} (hl : L ∈ arcAlg m x₀)
    (i : Fin N) :
    deriv (ann i) L = star (coeff i x₀) • amp (gainVec m x₀ L) (-(angle i)) ∧
    deriv (star (ann i)) L = coeff i x₀ • amp (lossVec m x₀ L) (angle i) := by
  constructor
  · simpa only [amp,gainVec,deriv,neg_mul] using arc_ann ann i x₀ L (par L) hm
      (fun x hx => (off_arc hl x hx).1)
  · exact arc_cre ann i x₀ L (par L) hm (fun x hx => (off_arc hl x hx).2)

omit [NeZero N] in
theorem block_real (n : Fin N → ℝ) (L : Op N) (i : Fin N) :
    ev (density n) (adjD L (star (ann i)*ann i)) =
      ((ev (density n) (adjD L (star (ann i)*ann i))).re : ℂ) := by
  rw [rate_block]
  simp [Complex.mul_re]

theorem rate_identity (n : Fin N → ℝ) (hm : m < N) {x₀ : Fin N} {L : Op N}
    (hl : L ∈ arcAlg m x₀) (i : Fin N) :
    (N : ℂ) * ev (density n) (adjD L (star (ann i) * ann i)) =
      ((gain m n x₀ L (angle i) * (1 - n i) - loss m n x₀ L (angle i) * n i : ℝ) : ℂ) := by
  obtain ⟨hu,hv⟩ := arc_derivatives hm hl i
  rw [block_real,rate_real,hu,hv,← Complex.ofReal_natCast,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [mul_sub, mul_left_comm (N:ℝ), square_coeff_star,
    mul_left_comm (N:ℝ), square_coeff, gain, loss]
  ring

theorem ring_rate {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1) (hm : m < N)
    {x₀ : Fin N} {L : Op N} (hl : L ∈ arcAlg m x₀) :
    Trig m (gain m n x₀ L) ∧ Trig m (loss m n x₀ L) ∧
    (∀ x : ℝ, 0 ≤ gain m n x₀ L x) ∧ (∀ x : ℝ, 0 ≤ loss m n x₀ L x) ∧
    ∀ i : Fin N, (N : ℂ) * ev (density n) (adjD L (star (ann i) * ann i)) =
      ((gain m n x₀ L (angle i) * (1 - n i) - loss m n x₀ L (angle i) * n i : ℝ) : ℂ) :=
  ⟨trig_square_neg _ _,trig_square _ _,fun _ => square_nonneg hn _,
    fun _ => square_nonneg hn _,rate_identity n hm hl⟩

end PriceOfLocality.RingCAR
