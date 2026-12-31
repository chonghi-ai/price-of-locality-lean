import PriceOfLocality.FProduct
import PriceOfLocality.FTrigBase

/-! Faithfulness and reality of the full Gram form, not just of a local restriction. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Matrix Finset
variable {N : ℕ}

theorem ev_square_sum (n : Fin N → ℝ) (X : Op N) :
    ev (density n) (star X * X) =
      ((∑ b, ∑ c, weight n b * ‖X c b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ev,trace,diag_apply,density,diagonal_mul]
  simp only [Matrix.mul_apply,Matrix.star_apply,
    Complex.star_def,Complex.conj_mul',Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem square_sum (n : Fin N → ℝ) (X : Op N) :
    square (density n) X = ∑ b, ∑ c, weight n b * ‖X c b‖ ^ 2 := by
  rw [square,ev_square_sum,Complex.ofReal_re]

theorem ev_square (n : Fin N → ℝ) (X : Op N) :
    ev (density n) (star X * X) = (square (density n) X : ℂ) := by
  rw [square_sum,ev_square_sum]

theorem square_nonneg {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Icc (0:ℝ) 1)
    (X : Op N) : 0 ≤ square (density n) X := by
  rw [square_sum]
  exact sum_nonneg fun b _ => sum_nonneg fun c _ =>
    mul_nonneg (weight_nonneg hn b) (sq_nonneg _)

theorem square_faithful {n : Fin N → ℝ} (hn : ∀ i, n i ∈ Set.Ioo (0:ℝ) 1)
    {X : Op N} (hz : square (density n) X = 0) : X = 0 := by
  rw [square_sum] at hz
  have hp (b c : Config N) : 0 ≤ weight n b * ‖X c b‖ ^ 2 :=
    mul_nonneg (weight_pos hn b).le (sq_nonneg _)
  ext c b : 1
  have hb := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hp i j)).mp
    hz b (mem_univ b)
  have hc := (sum_eq_zero_iff_of_nonneg (fun j _ => hp b j)).mp hb c (mem_univ c)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left
    (weight_pos hn b).ne'))

end PriceOfLocality.RingCAR
