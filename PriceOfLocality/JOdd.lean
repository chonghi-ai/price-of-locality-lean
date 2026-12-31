import PriceOfLocality.JRates

/-! Largest odd order and the two-sided scale (6.20). -/
noncomputable section
namespace PriceOfLocality.Joint
open Real

def oddOrder (u : ℝ) := 2 * ⌊(u-1)/2⌋₊ + 1

theorem oddOrder_spec {u : ℝ} (hu : 1 < u) :
    Odd (oddOrder u) ∧ (oddOrder u : ℝ) ≤ u ∧ u < (oddOrder u : ℝ)+2 ∧
      u/3 ≤ (oddOrder u : ℝ) := by
  have h1 := Nat.floor_le (show (0:ℝ) ≤ (u-1)/2 by linarith)
  have h2 := Nat.lt_floor_add_one ((u-1)/2)
  have h3 : (0:ℝ) ≤ ⌊(u-1)/2⌋₊ := by positivity
  refine ⟨⟨⌊(u-1)/2⌋₊, rfl⟩,?_⟩
  unfold oddOrder
  push_cast
  exact ⟨by linarith,by linarith,by linarith⟩

theorem large_scale {m β C x : ℝ} {J : ℕ}
    (hx : 0 < x) (hm : 0 < m) (hb : 0 < β)
    (hc : 0 < C) (he : exp x = β/m) (hj : 0 < (J : ℝ))
    (hmin : m / (C*x) / 3 ≤ J) (hmax : (J:ℝ) ≤ m / (C*x)) :
    π*C/2 * exp x * x ≤ π*β/(2*J) ∧ π*β/(2*J) ≤ (3*π*C/2)*exp x*x ∧
    (J:ℝ)^2/β^2 ≤ 1/(C^2*(exp x)^2*x^2) := by
  rw [he]
  have hl : (J:ℝ)*(C*x) ≤ m := (le_div_iff₀ (by positivity)).mp hmax
  have hu : m ≤ ((J:ℝ)*3)*(C*x) :=
    (div_le_iff₀ (by positivity)).mp ((div_le_iff₀ (by norm_num)).mp hmin)
  refine ⟨?_,?_,?_⟩
  · field_simp
    nlinarith only [hl]
  · field_simp
    nlinarith only [hu]
  · have h := pow_le_pow_left₀ (by positivity) hl 2
    field_simp
    nlinarith only [h]

end PriceOfLocality.Joint
