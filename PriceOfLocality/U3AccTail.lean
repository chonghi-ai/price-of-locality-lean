import PriceOfLocality.U3AccProduct

/-! Complete exterior portion of Theorem 6.4. The explicit choices
of core size and padding are supplied separately. -/
noncomputable section
namespace PriceOfLocality.U1
open Real

theorem tail_ratio {N k : ℕ} {h D x δ : ℝ} (hN : 1 ≤ N) (hh : 0 < h)
    (hD : 0 < D) (hd : 0 < δ) (hu : δ < 1)
    (hnu : exp (-h) / ((1-exp (-h))*(1-exp (-(2*h)))) ≤ (N:ℝ)-1)
    (hpad : 2 / (sinh D * (1-exp (-h))) ≤ -log (ripple h ^ 2) - log ((1-δ)/δ))
    (hx : U2.coreZ N k h ≤ x) (hk : log (x/U2.coreZ N k h) + D ≤ ((k:ℝ)+1)*h) :
    U2.edgeProduct (U2.coreZeros N k h) x ≤ δ/(1-δ) := by
  let w := log (x / U2.coreZ N k h)
  have hZ := U2.coreZ_positive hN k hh
  have hw : 0 ≤ w := log_nonneg ((one_le_div hZ).mpr hx)
  have hk' : w+D ≤ ((k:ℝ)+1)*h := hk
  have hup : 0 < 1-δ := sub_pos.mpr hu
  rw [ratio_grid hN hh (hZ.trans_le hx)]
  by_cases ho : OffGrid h w
  · rw [finite_grid_exp N k ho,← log_le_log_iff (exp_pos _) (div_pos hd hup),log_exp,
      show δ/(1-δ) = ((1-δ)/δ)⁻¹ by rw [inv_div],log_inv,neg_le_neg_iff]
    exact tail_cost hh hD hnu hpad hw hk ho
  · rw [finite_grid_zero hN hh hw (show w < ((k:ℝ)+1)*h by linarith only [hk',hD]) ho]
    exact (div_pos hd hup).le

end PriceOfLocality.U1
