import PriceOfLocality.D6LMul

/-! A nonreal zero forces a real quadratic divisor. Positivity survives
division by factors positive except at a single point, endpoints included. -/
noncomputable section
namespace PriceOfLocality.Dim
open Polynomial Set Filter Topology

theorem deg_quad (x y : ℝ) : (conjQuad x y).natDegree = 2 := by
  rw [conjQuad, natDegree_add_C, natDegree_pow, natDegree_X_sub_C, mul_one]

theorem affine_zero {p : ℝ[X]} (hd : p.natDegree < 2) {z : ℂ} (hz : z.im ≠ 0)
    (hr : p.eval₂ Complex.ofRealHom z = 0) : p = 0 := by
  have he : (p.coeff 0 : ℂ) + p.coeff 1 * z = 0 := by
    rw [p.as_sum_range_C_mul_X_pow' hd] at hr
    simpa [Finset.sum_range_succ] using hr
  have hi := congrArg Complex.im he
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add, Complex.zero_im] at hi
  have h1 := (mul_eq_zero.mp hi).resolve_right hz
  have h0 : p.coeff 0 = 0 := by simpa [h1] using he
  rw [p.as_sum_range_C_mul_X_pow' hd]
  simp [Finset.sum_range_succ, h0, h1]

theorem conjQuad_dvd {p : ℝ[X]} {z : ℂ} (hi : z.im ≠ 0)
    (hr : p.eval₂ Complex.ofRealHom z = 0) : conjQuad z.re z.im ∣ p := by
  let q := conjQuad z.re z.im
  have hd : q.natDegree = 2 := deg_quad _ _
  have hm : q.Monic := ((monic_X_sub_C z.re).pow 2).add_of_left
    (degree_lt_degree (by simp [natDegree_pow]))
  have hq : q.eval₂ Complex.ofRealHom z = 0 := by
    simp only [q, conjQuad, eval₂_add, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_pow]
    change (z-(z.re:ℂ))^2 + (z.im:ℂ)^2 = 0
    rw [show z-(z.re:ℂ) = (z.im:ℂ)*Complex.I by linear_combination -(Complex.re_add_im z)]
    rw [mul_pow, Complex.I_sq]
    ring
  apply (modByMonic_eq_zero_iff_dvd hm).mp
  apply affine_zero _ hi
  · have e := congrArg (fun r : ℝ[X] => r.eval₂ Complex.ofRealHom z) (modByMonic_add_div p hm)
    simpa only [eval₂_add, eval₂_mul, hq, zero_mul, add_zero, hr] using e
  · rw [← hd]
    exact natDegree_modByMonic_lt _ hm (by intro he; simp [he] at hd)

theorem quotient_nonneg {f g : ℝ[X]} {a : ℝ}
    (hf : ∀ x ∈ band, x ≠ a → 0 < f.eval x)
    (h : ∀ x ∈ band, 0 ≤ (f*g).eval x) : ∀ x ∈ band, 0 ≤ g.eval x := by
  have aux : ∀ x ∈ band, x ≠ a → 0 ≤ g.eval x := by
    intro x hx ha
    have hfg := h x hx
    rw [eval_mul] at hfg
    exact nonneg_of_mul_nonneg_right hfg (hf x hx ha)
  intro x hx
  by_cases hxa : x = a
  · subst x
    have ht : Tendsto (fun t => g.eval t) (𝓝 a) (𝓝 (g.eval a)) :=
      g.continuous.continuousAt
    rcases hx.2.lt_or_eq with ha | ha
    · apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Ioi a)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds ha)] with t h1 h2
      exact aux t ⟨hx.1.trans h1.le, h2.le⟩ h1.ne'
    · have h1 : (-1:ℝ) < a := by linarith
      apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Iio a)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds h1)] with t h2 h3
      exact aux t ⟨h3.le, h2.le.trans hx.2⟩ h2.ne
  · exact aux x hx hxa

end PriceOfLocality.Dim
