import PriceOfLocality.C6Linear

/-! Identification of the scalar amplitude squares with the chain gain
and loss polynomials for the realized linear jump types. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Fin.CommRing

variable {m l : ℕ} {n : ℝ → ℝ}

theorem derivative_lin (u : Fin (m+1) → ℂ) (hm : m < l+1) (j : Fin (m+1)) :
    gainVec m (0:Fin (l+1)) (lin u 0) j = 0 ∧
    lossVec m (0:Fin (l+1)) (lin u 0) j = u j • (1 : Op (l+1)) := by
  have hp : par (lin u (0:Fin (l+1))) = -lin u 0 := by
    simp only [lin,par_sum,par_smul,par_site,smul_neg,sum_neg_distrib]
  have hu (a : Op (l+1)) : RingCAR.deriv a (lin u 0) =
      ∑ i, u i • (a * site ann i.val + site ann i.val * a) := by
    rw [RingCAR.deriv,hp,neg_mul,sub_neg_eq_add]
    simp only [lin,zero_add,mul_sum,sum_mul,Matrix.smul_mul,Matrix.mul_smul,smul_add,
      sum_add_distrib]
  have he (i : Fin (m+1)) :
      ((i.val:Fin (l+1)) = (j.val:Fin (l+1))) ↔ i = j := by
    constructor
    · intro h
      exact Fin.ext (fin_inj (N:=l+1) (a:=i.val) (b:=j.val) (by omega)
        (by simpa only [Int.cast_natCast] using h) |> Int.ofNat_inj.mp)
    · exact fun h => by rw [h]
  have hcar (i : Fin (m+1)) :
      star (site ann (j.val:Fin (l+1))) * site ann i.val +
        site ann i.val * star (site ann j.val) = if i = j then 1 else 0 := by
    rw [add_comm (_ * _),site_ac ann ann_star_anti]
    simp only [he]
  constructor
  · simp only [gainVec,zero_add,hu,site_aa ann ann_anti,smul_zero,sum_const_zero]
  · simp only [lossVec,zero_add,hu,hcar,smul_ite,smul_zero]
    simp

theorem derivative_star_lin (u : Fin (m+1) → ℂ) (hm : m < l+1) (j : Fin (m+1)) :
    gainVec m (0:Fin (l+1)) (star (lin u 0)) j = star (u j) • (1 : Op (l+1)) ∧
    lossVec m (0:Fin (l+1)) (star (lin u 0)) j = 0 := by
  have hp : par (lin u (0:Fin (l+1))) = -lin u 0 := by
    simp only [lin,par_sum,par_smul,par_site,smul_neg,sum_neg_distrib]
  have hu (a : Op (l+1)) : RingCAR.deriv (star a) (star (lin u 0)) =
      star (RingCAR.deriv a (lin u 0)) := by
    rw [RingCAR.deriv,RingCAR.deriv,par_star,hp,star_neg,neg_mul,neg_mul,
      sub_neg_eq_add,sub_neg_eq_add,star_add,star_mul,star_mul,add_comm (_ * _)]
  obtain ⟨ha,hb⟩ := derivative_lin u hm j
  unfold gainVec at ha
  unfold lossVec at hb
  constructor
  · have h := hu (star (site ann ((0:Fin (l+1))+j.val)))
    rw [star_star] at h
    rw [gainVec,h,hb,star_smul,star_one]
  · rw [lossVec,hu,ha,star_zero]

theorem square_scalar (p : Fin (l+1) → ℝ) (z : ℂ) :
    square (density p) (z • (1 : Op (l+1))) = Complex.normSq z := by
  rw [square_smul,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
  simp [ev,trace_density]

theorem physical_rates (hn : symbol n) (u : Fin (m+1) → ℂ) (x : ℝ) :
    G m n (annihilate u) x = 0 ∧ Λ m n (annihilate u) x = linRate u x ∧
    G m n (star (annihilate u)) x = linRate u x ∧ Λ m n (star (annihilate u)) x = 0 := by
  obtain ⟨q,hq,hu,hv⟩ := exists_large ((ring_large m).and
    ((match_rates hn (annihilate_local u)).and (match_rates hn (loc_star (annihilate_local u)))))
  rw [← (hu 0).1,← (hu 0).2,← (hv 0).1,← (hv 0).2]
  have h (i : Fin (m+1)) := derivative_lin u hq i
  have h' (i : Fin (m+1)) := derivative_star_lin u hq i
  simp only [annihilate_eval,Pi.star_apply,Int.cast_zero,gain,loss,amp,(h _).1,(h _).2,
    (h' _).1,(h' _).2,smul_zero,sum_const_zero,smul_smul,← sum_smul,square_scalar]
  have e : (∑ j, wave (x*j.val) * u j) = ampl u x := by simp only [ampl,mul_comm]
  have e' : (∑ j, wave (-x*j.val) * star (u j)) = star (ampl u x) := by
    simp only [ampl,star_sum,star_mul,wave_star,neg_mul]
  rw [e,e',Complex.star_def,Complex.normSq_conj]
  simp [square,linRate,ev]

end PriceOfLocality.Chain
