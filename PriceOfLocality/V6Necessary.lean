import PriceOfLocality.V6Pair

/-! Necessity from total stationarity for arbitrary local jumps. No
linearity, parity or translation hypothesis is used here. -/
noncomputable section
namespace PriceOfLocality.Five
open Real RingCAR Finset

def Realizable (β : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : Op 5) (j : ι → Op 5),
    star H = H ∧ (∀ k, ∃ x, j k ∈ arcAlg 1 x) ∧
    total H j (gibbs β (ham 5)) = 0 ∧ ∃ k, ¬ ∃ z : ℂ, j k = z • (1 : Op 5)

theorem reflected_necessary {β : ℝ} (hb : 0 < β) {G L : ℝ → ℝ}
    (hg : Trig 1 G) (hl : Trig 1 L) (hg0 : ∀ x, 0 ≤ G x) (hl0 : ∀ x, 0 ≤ L x)
    (hbal : ∀ i : Fin 5, L (angle i) = exp (2*β*cos (angle i))*G (angle i))
    (hne : ¬((∀ x, G x = 0) ∧ (∀ x, L x = 0))) : phi β ≤ 0 := by
  obtain ⟨P,hP,hP0,hpe⟩ := nonnegative_evenPart hl hl0
  obtain ⟨Q,hQ,hQ0,hqe⟩ := nonnegative_evenPart hg hg0
  obtain ⟨p,q,hp,hq,hP'⟩ := polynomial_ramp hP hP0
  obtain ⟨u,v,hu,hv,hQ'⟩ := polynomial_ramp hQ hQ0
  have hm (t : ℝ) (ht : Node t) : g β t * ramp p q t = ramp u v t := by
    obtain ⟨i,rfl⟩ := nodes_iff.mp ht
    apply (balance_iff _ _ _ _).mp
    have ha := hbal (reflected i)
    rw [reflected_cos,reflected_periodic hl.periodic,reflected_periodic hg.periodic] at ha
    rw [← hP',← hQ',hpe,hqe,hbal,ha]
    ring
  apply affine_necessary hb hp hq _ hm
  rintro ⟨rfl,rfl⟩
  have he := hm tm (Or.inl rfl)
  simp only [ramp,zero_mul,add_zero,mul_zero] at he
  have hx := (add_eq_zero_iff_of_nonneg (mul_nonneg hu (sub_pos.mpr tm_upper).le)
    (mul_nonneg hv (show 0 ≤ 1+tm by linarith [tm_lower]))).mp he.symm
  have hu' := (mul_eq_zero.mp hx.1).resolve_right (sub_pos.mpr tm_upper).ne'
  have hv' := (mul_eq_zero.mp hx.2).resolve_right (show 0 < 1+tm by linarith [tm_lower]).ne'
  apply hne
  constructor
  · apply from_even_zero hg0
    intro x
    rw [← hqe,hQ',hu',hv']
    simp [ramp]
  · apply from_even_zero hl0
    intro x
    rw [← hpe,hP']
    simp [ramp]

theorem necessary {β : ℝ} (hb : 0 < β) (h : Realizable β) : β ≤ beta5 := by
  obtain ⟨ι,fi,H,j,_,hl,hs,k,hk⟩ := h
  choose x₀ hx using hl
  have hn (i : Fin 5) := Set.Ioo_subset_Icc_self (fermi_mem β i)
  have hr (l : ι) := ring_rate hn (show 1 < 5 by decide) (hx l)
  apply (phi_nonpos_iff hb).mp
  refine reflected_necessary hb
    (trig_finite univ _ (fun l => (hr l).1))
    (trig_finite univ _ (fun l => (hr l).2.1))
    (fun _ => sum_nonneg fun l _ => (hr l).2.2.1 _)
    (fun _ => sum_nonneg fun l _ => (hr l).2.2.2.1 _)
    (balance_gibbs (by decide) hx hs) ?_
  rintro ⟨hg,hd⟩
  apply hk
  apply zero_rates_scalar (fermi_mem β) (hx k)
  · exact fun x => (sum_eq_zero_iff_of_nonneg (fun l _ =>
      (hr l).2.2.1 x)).mp (hg x) k (mem_univ k)
  · exact fun x => (sum_eq_zero_iff_of_nonneg (fun l _ =>
      (hr l).2.2.2.1 x)).mp (hd x) k (mem_univ k)

end PriceOfLocality.Five
