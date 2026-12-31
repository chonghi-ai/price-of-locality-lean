import PriceOfLocality.U1Series

/-! Strict monotonicity of the ripple, before any theta identities. -/
noncomputable section
namespace PriceOfLocality.U1
open Real Set

theorem ripple_pos {h : ℝ} (hh : 0 < h) : 0 < ripple h := by
  rw [ripple_exp hh]
  exact exp_pos _

theorem ripple_lt_one {h : ℝ} (hh : 0 < h) : ripple h < 1 := by
  rw [ripple_exp hh,exp_lt_one_iff]
  linarith only [ray_half_pos hh]

theorem delta_pos {h : ℝ} (hh : 0 < h) : 0 < delta h :=
  div_pos (sq_pos_of_pos (ripple_pos hh)) (by positivity)

theorem delta_lt_half {h : ℝ} (hh : 0 < h) : delta h < 1/2 := by
  rw [delta,div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [ripple_pos hh,ripple_lt_one hh]

theorem half_strictAnti :
    StrictAntiOn (fun h => ray h (h/2)) (Ioi 0) := by
  intro h hh g hg hlt
  change 0 < h at hh
  change 0 < g at hg
  dsimp only
  rw [ray_half,ray_half]
  have hs (j : ℕ) : kernel (((j:ℝ)+1/2)*g) < kernel (((j:ℝ)+1/2)*h) := by
    exact kernel_strictAnti (show 0 < ((j:ℝ)+1/2)*h by positivity)
      (show 0 < ((j:ℝ)+1/2)*g by positivity)
      (mul_lt_mul_of_pos_left hlt (by positivity))
  exact (half_summable hg).tsum_lt_tsum (fun j => (hs j).le) (hs 0) (half_summable hh)

theorem ripple_strictMono : StrictMonoOn ripple (Ioi 0) := by
  intro h hh g hg hlt
  rw [ripple_exp hh,ripple_exp hg,exp_lt_exp]
  exact neg_lt_neg (mul_lt_mul_of_pos_left (half_strictAnti hh hg hlt) (by norm_num))

theorem delta_strictMono : StrictMonoOn delta (Ioi 0) := by
  intro h hh g hg hlt
  rw [delta,delta,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_lt_pow_left₀ (ripple_strictMono hh hg hlt) (ripple_pos hh).le
    (by decide : (2:ℕ) ≠ 0)]

end PriceOfLocality.U1
