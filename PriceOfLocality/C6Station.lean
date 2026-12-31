import PriceOfLocality.C6Linear
import PriceOfLocality.C6Sampling

/-! Exact finite stationary products and passage to the local even domain. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Fin.CommRing Topology

variable {m : ℕ} {u v : Fin (m+1) → ℂ} {n : ℝ → ℝ}

theorem finite_pair_station (hp : ∀ x, 0 < linRate u x + linRate v x)
    (he : ∀ x, n x * (linRate u x + linRate v x) = linRate v x) (l : ℕ) :
    total 0 (translates (fun _ : Unit => u) (fun _ : Unit => v))
      (density (pointSamples n l)) = 0 := by
  have h (i : Fin (l+1)) :
      0 < sumRate (fun _ : Unit => u) (angle i) + sumRate (fun _ : Unit => v) (angle i) := by
    simpa only [sumRate,Fintype.sum_unique] using hp (angle i)
  have e : pointSamples n l = occRate
      (sumRate (fun _ : Unit => u) ∘ angle) (sumRate (fun _ : Unit => v) ∘ angle) := by
    funext i
    simp only [pointSamples,occRate,Function.comp_apply,sumRate,Fintype.sum_unique]
    exact (eq_div_iff (hp (angle i)).ne').mpr (he _)
  rw [e]
  simpa only [modeH,Complex.ofReal_zero,zero_smul,sum_const_zero] using
    translated_stationary (fun _ : Unit => u) (fun _ : Unit => v) (fun _ => 0) h

theorem finite_pair_test (hp : ∀ x, 0 < linRate u x + linRate v x)
    (he : ∀ x, n x * (linRate u x + linRate v x) = linRate v x)
    (l : ℕ) (A : Op (l+1)) :
    (∑ x : Fin (l+1), ev (density (pointSamples n l)) (adjD (lin u x) A)) +
      (∑ x : Fin (l+1), ev (density (pointSamples n l)) (adjD (star (lin v x)) A)) = 0 := by
  have h := congrArg (fun T => Matrix.trace (T * A)) (finite_pair_station hp he l)
  simpa only [total,zero_mul,mul_zero,sub_self,smul_zero,zero_add,
    translates,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_unique,
    Sum.elim_inl,Sum.elim_inr,add_mul,sum_mul,Matrix.trace_add,Matrix.trace_sum,
    duality,Matrix.trace_zero] using h

theorem translated_limit {A L : Fam} (hn : interior n) (ha : A ∈ localAlg)
    (hea : EvenObs A) (hl : L ∈ localAlg) :
    Tendsto (fun l : ℕ => ∑ x : Fin (l+1),
      ev (density (pointSamples n l)) (adjD (L x.val l) (A 0 l))) atTop
      (𝓝 (averaged true (dataK n) L A)) := by
  obtain ⟨w,hw⟩ := support_finite ha
  obtain ⟨v,hv⟩ := support_finite hl
  have h := (translated_support true hv hw hea).2.limit (point_samples hn.symb hn.2.1)
  simpa only [averaged,ActionOp,↓reduceIte,D,tau,add_zero] using h

theorem pair_stationary (hn : interior n) (hp : ∀ x, 0 < linRate u x + linRate v x)
    (he : ∀ x, n x * (linRate u x + linRate v x) = linRate v x) :
    stationaryEven n 0 (linearPair u v) := by
  intro A ha hea
  have hu := translated_limit hn ha hea (loc_le _ (annihilate_local u))
  have hv := translated_limit hn ha hea (loc_le _ (loc_star (annihilate_local v)))
  rw [action,averaged_zero_H (symbol_available hn.symb),mul_zero,zero_add,
    Fintype.sum_bool,add_comm]
  apply tendsto_nhds_unique (hu.add hv)
  apply tendsto_const_nhds.congr'
  refine Eventually.of_forall fun l => ?_
  simp only [Pi.star_apply,annihilate_eval,Int.cast_natCast,Fin.cast_val_eq_self]
  exact (finite_pair_test hp he l (A 0 l)).symm

end PriceOfLocality.Chain
