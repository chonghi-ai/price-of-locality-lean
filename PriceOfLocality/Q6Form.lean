import PriceOfLocality.Q6Chain

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

variable {N : ℕ}
def analysisVec (V : Fin N → Fin k → ℂ) (u : Fin k → ℂ) (r : Fin N) : ℂ :=
  ∑ i, V r i * u i

theorem form_sum (V : Fin N → Fin k → ℂ) (u : Fin k → ℂ) (n : Fin N → ℝ)
    (A : Mat k) (h : ∀ i j, A i j = ∑ r, (n r:ℂ)*star (V r i)*V r j) :
    form A u = ∑ r, n r * Complex.normSq (analysisVec V u r) := by
  let w (r : Fin N) (i j : Fin k) := star (u i) * u j * ((n r:ℂ) * star (V r i) * V r j)
  have hs : (∑ i, ∑ j, star (u i)*u j*A i j) = ∑ r, ∑ i, ∑ j, w r i j := by
    simp only [h,Finset.mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [form,hs,Complex.re_sum]
  apply sum_congr rfl
  intro r _
  have eq : ∑ i, ∑ j, w r i j = ((n r * Complex.normSq (analysisVec V u r) : ℝ):ℂ) := by
    rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,← Complex.star_def,analysisVec,star_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,StarMul.star_mul,w]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq,Complex.ofReal_re]

theorem size_sum (V : Fin N → Fin k → ℂ) (u : Fin k → ℂ)
    (h : ∀ i j, ∑ r, star (V r i)*V r j = if i = j then 1 else 0) :
    ∑ r, Complex.normSq (analysisVec V u r) = size u := by
  have eq := form_sum V u (fun _ => 1) 1 (by intro i j; simp only [Complex.ofReal_one,
    one_mul,h,one_apply])
  simp only [one_mul] at eq
  rw [← eq]
  simp [form,one_apply,size,Complex.re_sum,← Complex.normSq_eq_conj_mul_self]

theorem weighted_bound (n : Fin N → ℝ) (u : Fin N → ℂ) {r : ℝ}
    (h : ∀ i, |n i| ≤ r) : |∑ i, n i * Complex.normSq (u i)| ≤ r * size u := by
  rw [size,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (h i) (Complex.normSq_nonneg _)

theorem form_bound {A : Mat k} (h : A.IsHermitian) (u : Fin k → ℂ) :
    |form A u| ≤ opNorm h * size u := by
  let V (r i : Fin k) := star (h.eigenvectorUnitary.val i r)
  have eq (i j : Fin k) : A i j = ∑ r, (h.eigenvalues r:ℂ) * star (V r i) * V r j := by
    rw [diag_expansion h i j]
    simp only [V,star_star]
    exact sum_congr rfl fun _ _ => by ring
  have hv (i j : Fin k) : ∑ r, star (V r i)*V r j = if i = j then 1 else 0 := by
    simp only [V,star_star,complete]
  rw [form_sum V u _ A eq]
  have b := weighted_bound _ (analysisVec V u) ((opNorm_le h _).mp le_rfl).2
  rwa [size,size_sum V u hv] at b

theorem form_sub (A B : Mat k) (u : Fin k → ℂ) :
    form (A-B) u = form A u - form B u := by
  simp only [form,sub_apply,mul_sub,sum_sub_distrib,Complex.sub_re]

end PriceOfLocality.Marginal
