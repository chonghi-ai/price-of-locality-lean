import PriceOfLocality.U2Core

/-! The finite choices in (6.8), (6.9), (6.15).
The tail length depends on the preliminary scale 2N, not on the eventual Z. -/
noncomputable section
namespace PriceOfLocality.U2
open Real Finset

def threshold (N : ℕ) (b D : ℝ) : ℝ :=
  log (max b (2*(N:ℝ))/(2*N)) + D

def tailLength (N : ℕ) (b D h : ℝ) : ℕ :=
  ⌈threshold N b D / h - 1⌉₊

theorem tailLength_le {N j : ℕ} {b D h : ℝ} (hh : 0 < h) :
    tailLength N b D h ≤ j ↔ threshold N b D ≤ ((j:ℝ)+1)*h := by
  rw [tailLength,Nat.ceil_le,sub_le_iff_le_add,div_le_iff₀ hh]

theorem tailLength_least (N : ℕ) (b D : ℝ) {h : ℝ} (hh : 0 < h) :
    IsLeast {j : ℕ | threshold N b D ≤ ((j:ℝ)+1)*h} (tailLength N b D h) :=
  ⟨(tailLength_le hh).mp le_rfl,fun _ hj => (tailLength_le hh).mpr hj⟩

theorem tailLength_zero (N : ℕ) (b D : ℝ) {h : ℝ} (hh : 0 < h) :
    tailLength N b D h = 0 ↔ threshold N b D ≤ h := by
  simpa using (tailLength_le (N:=N) (b:=b) (D:=D) (j:=0) hh)

def coreZ (N k : ℕ) (h : ℝ) : ℝ :=
  2*((N:ℝ)-1+(1-exp (-((k:ℝ)+1)*h))/(1-exp (-h)))

def coreZeros (N k : ℕ) (h : ℝ) : Multiset ℝ :=
  Multiset.replicate N (coreZ N k h) +
    (range k).val.map (fun j : ℕ => coreZ N k h * exp (((j:ℝ)+1)*h))

theorem coreZ_sum (N k : ℕ) {h : ℝ} (hh : 0 < h) :
    coreZ N k h = 2*((N:ℝ) + ∑ j ∈ range k, exp (-(((j:ℝ)+1)*h))) := by
  have hd : 0 < 1 - exp (-h) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hf (j : ℕ) : exp (-h)^(j+1) = exp (-(((j:ℝ)+1)*h)) := by
    rw [← exp_nat_mul]
    push_cast
    congr 1
    ring
  have hs : (1-exp (-((k:ℝ)+1)*h))/(1-exp (-h)) =
      ∑ j ∈ range (k+1), exp (-h)^j := by
    rw [div_eq_iff hd.ne',neg_mul,← hf]
    linarith only [geom_sum_mul (exp (-h)) (k+1)]
  rw [coreZ,hs,sum_range_succ',pow_zero]
  simp only [hf]
  ring

theorem coreZ_lower (N k : ℕ) {h : ℝ} (hh : 0 < h) :
    2*(N:ℝ) ≤ coreZ N k h := by
  rw [coreZ_sum N k hh]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => (exp_pos _).le)) (by norm_num)

theorem coreZ_positive {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < coreZ N k h := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  exact (by positivity : 0 < 2*(N:ℝ)).trans_le (coreZ_lower N k hh)

theorem coreZeros_card (N k : ℕ) (h : ℝ) :
    (coreZeros N k h).card = N+k := by
  simp [coreZeros]

theorem coreZeros_lower {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ z ∈ coreZeros N k h, coreZ N k h ≤ z := by
  intro z hz
  rw [coreZeros,Multiset.mem_add] at hz
  rcases hz with hz | hz
  · exact (Multiset.mem_replicate.mp hz).2.ge
  · obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hz
    exact le_mul_of_one_le_right (coreZ_positive hN k hh).le
      (one_le_exp_iff.mpr (by positivity))

theorem coreZeros_recip {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    recipSum (coreZeros N k h) = 1/2 := by
  have hp := coreZ_positive hN k hh
  rw [recipSum,coreZeros,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,
    Multiset.sum_replicate,nsmul_eq_mul,Multiset.map_map]
  rw [← Finset.sum_eq_multiset_sum]
  simp only [Function.comp_apply,mul_inv,← exp_neg]
  rw [← Finset.mul_sum,mul_comm (coreZ _ _ _)⁻¹,← add_mul]
  have hsum := coreZ_sum N k hh
  rw [← div_eq_mul_inv,div_eq_iff hp.ne']
  linarith only [hsum]

theorem coreZeros_zero (N : ℕ) {h : ℝ} (hh : 0 < h) :
    coreZ N 0 h = 2*(N:ℝ) ∧
    coreZeros N 0 h = Multiset.replicate N (2*(N:ℝ)) := by
  have he : coreZ N 0 h = 2*(N:ℝ) := by simp [coreZ_sum N 0 hh]
  exact ⟨he,by simp [coreZeros,he]⟩

end PriceOfLocality.U2
