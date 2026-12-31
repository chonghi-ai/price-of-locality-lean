import PriceOfLocality.S6Angle

/-! Derive Landen's transformation for the exact angular integral. -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set

variable {s : ℝ}

theorem transformed_root (hs : s ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (π/2)) :
    √(1-s^2*sin (phi (descend s) t)^2) =
      (1-descend s * sin t^2) / (1+descend s * sin t^2) := by
  let u := descend s
  have hu := descend_mem hs
  have hb := phi_bound hu ht
  have hd := phiDen hu t
  have ht0 := phiNum hu t
  rw [phi, sin_arcsin (by linarith [hb.1]) hb.2]
  change √(1-s^2*phiSin u t ^ 2) = (1-u*sin t^2)/(1+u*sin t^2)
  have eq : 1-s^2*phiSin u t^2 = ((1-u*sin t^2)/(1+u*sin t^2))^2 := by
    rw [phiSin,div_pow,mul_pow,←mul_div_assoc,←mul_assoc,descend_sq hs]
    unfold u
    field_simp
    ring
  rw [eq, sqrt_sq (div_pos ht0 hd).le]

theorem landed_integrand (hs : s ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (π/2)) :
    (integrand s ∘ phi (descend s)) t * phiSpeed (descend s) t =
    (1+descend s) * integrand (descend s) t := by
  have hu := descend_mem hs
  have hd := phiDen hu t
  have hq := phiNum hu t
  rw [Function.comp_apply, integrand, transformed_root hs ht, phiSpeed, integrand]
  field_simp

theorem K_descend (hs : s ∈ Ioo (0:ℝ) 1) :
    K s = (1+descend s) * K (descend s) := by
  have hu := descend_mem hs
  have hp := (half_pos pi_pos).le
  have e := intervalIntegral.integral_comp_mul_deriv'' (a := (0:ℝ)) (b := π/2)
    (phi_cont hu).continuousOn
    (f' := phiSpeed (descend s))
    (fun x hx => (phi_deriv hu (x := x) (by rwa [min_eq_left hp,max_eq_right hp] at hx)).hasDerivWithinAt)
    (phiSpeed_cont hu).continuousOn (integrand_cont hs).continuousOn
  have e₀ : phi (descend s) 0 = 0 := by simp [phi,phiSin]
  have e₁ : phi (descend s) (π/2) = π/2 := by
    have hd := hu.1
    rw [phi,phiSin,sin_pi_div_two,one_pow,mul_one,mul_one,div_self (by positivity),arcsin_one]
  rw [e₀,e₁] at e
  rw [K, ←e, K, ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hp]
  exact fun t ht => landed_integrand hs ht

theorem mu_double (hs : s ∈ Ioo (0:ℝ) 1) : mu (descend s) = 2*mu s := by
  have hu := descend_mem hs
  have hi := K_descend (compMod_mem hu)
  rw [descend_comp hs, show 1+compMod s = 2/(1+descend s) by
    have hp := (compMod_mem hs).1
    rw [eq_div_iff (by have := hu.1; positivity)]
    unfold descend
    field_simp
    ring] at hi
  rw [mu,mu,hi,K_descend hs]
  have hd := hu.1
  have hk := K_pos hu
  field_simp

end PriceOfLocality.Ell
