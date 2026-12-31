import PriceOfLocality.Q6Ring

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain Fin.CommRing
variable {N : ℕ} [NeZero N]

def labels (N : ℕ) (i : Fin N) : ℤ := i.val
def allCov (n : Fin N → ℝ) := restrictC (ringCov n) (labels N)
theorem labels_cast (i : Fin N) : (labels N i : Fin N) = i := by simp [labels]
theorem labels_inj : Function.Injective (fun i => (labels N i : Fin N)) := by
  simp only [labels_cast]; exact Function.injective_id

theorem allCov_entry (n : Fin N → ℝ) (i j : Fin N) :
    allCov n i j = ev (density n) (star (site ann i) * site ann j) := by
  simpa only [labels_cast] using (mom_site n (labels N i) (labels N j)).symm

def modePacket (r i : Fin N) : ℂ := star (coeff r i)

omit [NeZero N] in
theorem packet_unit (r : Fin N) : size (modePacket r) = 1 := by
  apply Complex.ofReal_injective
  rw [size,Complex.ofReal_sum]
  simp only [modePacket,Complex.normSq_eq_conj_mul_self,← Complex.star_def,
    star_star,Complex.ofReal_one]
  simp_rw [mul_comm (coeff r _)]
  exact (coeff_ortho r r).trans (if_pos rfl)

theorem packet_exact (n : Fin N → ℝ) (r : Fin N) : form (allCov n) (modePacket r) = n r := by
  have he (j : Fin N) : analysisVec (siteRows N (labels N)) (modePacket r) j =
      if r = j then 1 else 0 := by
    simp only [analysisVec,siteRows,modePacket,labels_cast]
    simp_rw [mul_comm (coeff j _)]
    exact coeff_ortho r j
  rw [allCov,ring_form,sum_eq_single r]
  · simp [he]
  · intro j _ hj
    simp [he,Ne.symm hj]
  simp

def sitePacket (f : Fin N → ℂ) := ∑ i, star (f i) • site ann i

theorem packet_local (n : Fin N → ℝ) (f : Fin N → ℂ) :
    (ev (density n) (star (sitePacket f)*sitePacket f)).re =
      form (allCov n) (star f) := by
  simp only [sitePacket,star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,ev_sum,ev_smul,form,Pi.star_apply,star_star,allCov_entry]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def waveTest (n p : Fin N → ℝ) (f : Fin N → ℂ) :=
  |(ev (density n) (star (sitePacket f)*sitePacket f)).re -
    (ev (density p) (star (sitePacket f)*sitePacket f)).re|

theorem waveTest_eq (n p : Fin N → ℝ) (f : Fin N → ℂ) :
    waveTest n p f = |form (allCov n-allCov p) (star f)| := by
  rw [waveTest,packet_local,packet_local,form_sub]

theorem ring_accuracy (n p : Fin N → ℝ) :
    (∃ h : (allCov n - allCov p).IsHermitian, opNorm h = ringError n p) ∧
    IsGreatest {r | ∃ f, size f = 1 ∧ r = waveTest n p f} (ringError n p) := by
  have he (q : Fin N → ℝ) : (allCov q).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply,allCov,restrictC,of_apply,ringCov,mom_star,neg_sub]
  have h := (he n).sub (he p)
  obtain ⟨⟨i,hi⟩,hb⟩ := ring_worst n p
  change |n i-p i| = _ at hi
  have hw : |form (allCov n - allCov p) (modePacket i)| = ringError n p := by
    rw [form_sub,packet_exact,packet_exact,hi]
  have hs (f : Fin N → ℂ) : size (star f) = size f := by simp [size]
  constructor
  · refine ⟨h,le_antisymm ?_ ?_⟩
    · rw [opNorm_le]
      refine ⟨(abs_nonneg _).trans_eq hi,fun j => ?_⟩
      have e := ring_quad n p labels_inj (fun i => h.eigenvectorUnitary.val i j)
      change |form (allCov n-allCov p) _| ≤ _ at e
      rwa [form_eigen h,col_size,mul_one] at e
    · have b := form_bound h (modePacket i)
      rwa [packet_unit,mul_one,hw] at b
  · refine ⟨⟨star (modePacket i),by rw [hs,packet_unit],by rw [waveTest_eq,star_star,hw]⟩,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    rw [waveTest_eq]
    simpa only [hs,hf,mul_one] using ring_quad n p labels_inj (star f)

end PriceOfLocality.Marginal
