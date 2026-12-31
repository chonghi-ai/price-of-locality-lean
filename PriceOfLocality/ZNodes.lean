import PriceOfLocality.FBase
import PriceOfLocality.Trig

/-! Real grid representatives and the exact number of distinct cosine nodes.
No symmetry of the rates is assumed. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Real

def reflected {N : ℕ} (i : Fin N) : Fin N :=
  if h : i.val = 0 then i else ⟨N - i.val, by omega⟩

theorem reflected_angle {N : ℕ} {i : Fin N} (hi : i.val ≠ 0) :
    angle (reflected i) = -angle i + 2*π := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  simp only [reflected, dif_neg hi, angle, Nat.cast_sub i.isLt.le]
  field_simp
  ring

theorem reflected_periodic {N : ℕ} {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (i : Fin N) : f (angle (reflected i)) = f (-angle i) := by
  by_cases hi : i.val = 0
  · simp [reflected, hi, angle]
  · rw [reflected_angle hi, hf]

theorem reflected_cos {N : ℕ} (i : Fin N) :
    cos (angle (reflected i)) = cos (angle i) :=
  (reflected_periodic Real.cos_periodic i).trans (Real.cos_neg _)

def firstIndices {N n : ℕ} (hN : 0 < N) (hn : 2*n ≤ N) (i : Fin (n+1)) : Fin N :=
  ⟨i.val, by omega⟩

theorem first_angle_bounds {N n : ℕ} (hN : 0 < N) (hn : 2*n ≤ N) (i : Fin (n+1)) :
    angle (firstIndices hN hn i) ∈ Set.Icc 0 π := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hi : 2*(i.val:ℝ) ≤ N := by exact_mod_cast (show 2*i.val ≤ N by omega)
  change 0 ≤ 2*π*i.val/N ∧ 2*π*i.val/N ≤ π
  refine ⟨by positivity,(div_le_iff₀ hN').mpr ?_⟩
  rw [mul_comm 2 π, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi pi_pos.le

theorem first_cosines {N n : ℕ} (hN : 0 < N) (hn : 2*n ≤ N) :
    StrictAnti (fun i : Fin (n+1) => cos (angle (firstIndices hN hn i))) := by
  intro i j hij
  apply strictAntiOn_cos (first_angle_bounds hN hn i) (first_angle_bounds hN hn j)
  have hi : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hi (by positivity : 0 < 2*π))
    (by exact_mod_cast hN : (0:ℝ) < N)

theorem cosine_card {N : ℕ} (hN : 0 < N) :
    (Finset.univ.image (fun i : Fin N => cos (angle i))).card = N/2+1 := by
  have h2 : 2*(N/2) ≤ N := by omega
  let f := firstIndices hN h2
  have hi : (Finset.univ.image (fun i : Fin N => cos (angle i))) =
      Finset.univ.image (fun j : Fin (N/2+1) => cos (angle (f j))) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases h : i.val ≤ N/2
      · exact ⟨⟨i.val,by omega⟩,rfl⟩
      · have hj : (reflected i).val ≤ N/2 := by
          simp only [reflected,dif_neg (show i.val ≠ 0 by omega)]
          omega
        exact ⟨⟨(reflected i).val,by omega⟩,reflected_cos i⟩
    · rintro ⟨j,rfl⟩
      exact ⟨f j,rfl⟩
  rw [hi, Finset.card_image_of_injective _ (first_cosines hN h2).injective,
    Finset.card_univ, Fintype.card_fin]

theorem cosine_count {N m : ℕ} (hN : 4*m+2 ≤ N) :
    2*m+2 ≤ (Finset.univ.image (fun i : Fin N => cos (angle i))).card := by
  rw [cosine_card (by omega)]
  omega

end PriceOfLocality.RingCAR
