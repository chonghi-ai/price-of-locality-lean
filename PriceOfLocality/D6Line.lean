import PriceOfLocality.D6Value

/-! A coordinate line turns each squared modulus into a trig polynomial
of degree at most m. The minimum can only rise, the maximum can only fall. -/
noncomputable section
namespace PriceOfLocality.Dim
open RingCAR Finset Real
variable {D m K : ℕ} {δ β μ : ℝ} {u v : Pt (D+1) → ℝ} {f : Pt (D+1) → ℂ}

def line (y : Pt D) (s : ℝ) : Pt (D+1) := Fin.cons s y

def level (μ : ℝ) (y : Pt D) : ℝ := μ/2 - ∑ j, cos (y j)

theorem trig_modes {ι : Type} [Fintype ι] (k : ι → Fin (m+1)) (c : ι → ℂ) :
    Trig m (fun x => Complex.normSq (∑ i, wave (x*(k i).val) * c i)) := by
  have hreal (z : ℂ) : Complex.normSq z = (star z * z).re := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  simp only [hreal,star_sum,star_mul,sum_mul,mul_sum,Complex.re_sum]
  apply trig_finite
  intro i
  apply trig_finite
  intro j
  convert trig_difference (star (c j) * c i) (k j) (k i) using 1
  ext x
  congr 1
  ring

theorem Box.trig_line (hf : Box 0 m f) (y : Pt D) :
    Trig m (fun x => Complex.normSq (f (line y x))) := by
  obtain ⟨ι,fi,k,c,hk,he⟩ := hf
  let r : ι → Fin (m+1) := fun i => ⟨(k i 0).toNat, by have := hk i 0; omega⟩
  let b : ι → ℂ := fun i => c i * wave (phase (fun j => k i j.succ) y)
  have heq (x : ℝ) : f (line y x) = ∑ i, wave (x*(r i).val) * b i := by
    rw [he]
    apply sum_congr rfl
    intro i _
    have hcast : ((r i).val : ℝ) = (k i 0:ℝ) := by
      change ((k i 0).toNat : ℝ) = (k i 0 : ℝ)
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (hk i 0).1]
    rw [hcast]
    unfold phase
    rw [Fin.sum_univ_succ,wave_add]
    simp only [line,Fin.cons_zero,Fin.cons_succ,b,phase]
    ring
  simp only [heq]
  exact trig_modes r b

theorem Rate.trig_line (hu : Rate m K u) (y : Pt D) :
    Trig m (fun x => u (line y x)) := by
  obtain ⟨ι,fi,a,_,ha,he⟩ := hu
  simp only [he]
  exact trig_finite _ _ (fun i => (ha i).trig_line y)

theorem occupation_line (β μ : ℝ) (y : Pt D) (x : ℝ) :
    occupation β μ (line y x) = fillTarget β (level μ y) (cos x) := by
  simp only [occupation,energy,Fin.sum_univ_succ,line,Fin.cons_zero,Fin.cons_succ,
    fillTarget, level]
  ring_nf

theorem Feasible.on_line (h : Feasible m δ β μ u v) (y : Pt D) :
    FillFeasible m δ β (level μ y) (fun x => u (line y x)) (fun x => v (line y x)) := by
  obtain ⟨⟨_,hu⟩,⟨_,hv⟩,hp,he⟩ := h
  refine ⟨hu.trig_line y,hv.trig_line y,fun _ => hu.nonneg _,fun _ => hv.nonneg _,
    fun _ => hp _,fun x => ?_⟩
  simpa only [occupation_line] using he (line y x)

theorem Feasible.restrict_ratio (h : Feasible m δ β μ u v) (y : Pt D) :
    ratio u v ≤ circGap (fun x => u (line y x)) (fun x => v (line y x)) := by
  have hy := h.on_line y
  obtain ⟨⟨⟨s,hs⟩,_⟩,⟨⟨t,ht⟩,_⟩⟩ := hy.extrema
  refine div_le_div₀ hy.pos_bounds.1.le ?_ hy.pos_bounds.2.2 ?_
  · exact h.extrema.1.2 ⟨line y s,hs⟩
  · exact h.extrema.2.2 ⟨line y t,ht⟩

end PriceOfLocality.Dim
