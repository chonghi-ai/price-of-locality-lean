import PriceOfLocality.R6Trig
import PriceOfLocality.R6Poly

/-! Reflect the balance law about a maximum of the dispersion, so that the
exponent and the two products become ordinary polynomials in cosine. -/
noncomputable section
namespace PriceOfLocality.RingCAR
open Real Set Filter Topology Polynomial

theorem trig_rigid {m : ℕ} {f : ℝ → ℝ} (hf : Trig m f) {a : ℝ}
    (h : ∀ᶠ t in 𝓝 a, f t = 0) (t : ℝ) : f t = 0 := by
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp h
  have hu := trig_translate (trig_prod hf hf) a
  obtain ⟨P,_,hp⟩ := hu.evenPart
  have hp0 : P = 0 := by
    apply eq_of_infinite_eval_eq
    have hsub : Ioo 0 (min r π) ⊆ Icc 0 π := fun x hx =>
      ⟨hx.1.le,(lt_min_iff.mp hx.2).2.le⟩
    apply ((Ioo_infinite (lt_min hr pi_pos)).image (strictAntiOn_cos.injOn.mono hsub)).mono
    rintro _ ⟨x,hx,rfl⟩
    have hp' : f (a+x) = 0 := H (by simpa [Real.dist_eq,abs_of_pos hx.1] using
      (lt_min_iff.mp hx.2).1)
    have hm' : f (a+ -x) = 0 := H (by simpa [Real.dist_eq,abs_of_pos hx.1] using
      (lt_min_iff.mp hx.2).1)
    simp [hp,hp',hm']
  have h1 := hp (t-a)
  rw [hp0,eval_zero,add_sub_cancel] at h1
  nlinarith [sq_nonneg (f (a+ -(t-a)))]

theorem trig_pair_ne {m : ℕ} {f : ℝ → ℝ} (hf : Trig m f) {a : ℝ}
    (ha : f a ≠ 0) (c : ℝ) : ∃ x, f (c+x) * f (c-x) ≠ 0 := by
  by_contra! he
  have hh : ∀ᶠ t in 𝓝 (a-c), f (c+t) ≠ 0 :=
    (trig_translate hf c).continuous.continuousAt.eventually_ne (by simpa using ha)
  apply ha
  have hg : ∀ᶠ t in 𝓝 (a-c), f (c+ -t) = 0 :=
    hh.mono fun x hx => by simpa only [sub_eq_add_neg] using (mul_eq_zero.mp (he x)).resolve_left hx
  simpa using trig_rigid (trig_reflect (trig_translate hf c)) hg (c-a)

theorem nonrational {m l d : ℕ} {ε G L : ℝ → ℝ} {β : ℝ}
    (he : Trig d ε) (hg : Trig m G) (hl : Trig l L) (hb : 0 < β)
    (hne : ¬ ∃ c, ∀ x, ε x = c) (h : ∀ x, L x = Real.exp (β * ε x) * G x) :
    ∀ x, G x = 0 ∧ L x = 0 := by
  have hc : IsCompact (range ε) := by
    rw [← he.periodic.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image he.continuous
  obtain ⟨⟨c,hc⟩,hu⟩ := hc.isGreatest_sSup (range_nonempty ε)
  have hmax (y : ℝ) : ε y ≤ ε c := by rw [hc]; exact hu (mem_range_self y)
  intro x
  suffices hz : G x = 0 by simp [h,hz]
  by_contra hx
  obtain ⟨P,hp⟩ := trig_pair hl c
  obtain ⟨Q,hq⟩ := trig_pair hg c
  obtain ⟨R,_,hr⟩ := (trig_translate he c).evenPart
  let E := C (2*β)*R
  have hE (y : ℝ) : E.eval (cos y) = β*ε (c+y)+β*ε (c-y) := by
    rw [show E = _ from rfl,eval_mul,eval_C,hr,sub_eq_add_neg]
    ring
  have hq0 : Q ≠ 0 := by
    obtain ⟨z,hz⟩ := trig_pair_ne hg hx c
    intro H
    rw [← hq,H,eval_zero] at hz
    contradiction
  obtain ⟨a,ha⟩ := exp_poly_const (P:=P) (E:=E) hq0 (fun y => by
    rw [hp,hq,hE,exp_add,h,h]; ring)
  apply hne
  refine ⟨ε c,fun y => ?_⟩
  have hi := (ha (cos (y-c))).trans (ha (cos 0)).symm
  rw [hE,hE,add_sub_cancel,add_zero,sub_zero] at hi
  apply le_antisymm (hmax _)
  apply le_of_mul_le_mul_left _ hb
  linarith [mul_le_mul_of_nonneg_left (hmax (c-(y-c))) hb.le]

end PriceOfLocality.RingCAR
