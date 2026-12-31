import PriceOfLocality.C6Compatible

/-! Reflection of equality in a collision-free window, and local test examples. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Fin.CommRing Filter

variable {W : Set ℤ} {X Y : Fam} {K : Cov} {m : ℕ}

def diameterLE (W : Set ℤ) (m : ℕ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, (x-y).natAbs ≤ m

theorem win_diam (m : ℕ) : diameterLE (win m) m := by
  intro x hx y hy
  change 0 ≤ x ∧ x ≤ m at hx
  change 0 ≤ y ∧ y ≤ m at hy
  omega

theorem const_mom {N : ℕ} [NeZero N] (z : ℝ) (d : ℤ) (hd : d.natAbs < N) :
    fMom (N:=N) (fun _ => z) d = (z:ℂ)*(if d = 0 then 1 else 0) := by
  rw [← mom_one_small hd]
  simp only [fMom,Complex.ofReal_one,one_mul,← mul_sum,mul_left_comm (N:ℂ)⁻¹]

theorem constant_agree {l j : ℕ} (z : ℝ) (hw : diameterLE W m) (hl : m < l+1)
    (hj : m < j+1) :
    agree W (ringCov (fun _ : Fin (l+1) => z)) (ringCov (fun _ : Fin (j+1) => z)) := by
  intro x hx y hy
  have hu := hw x hx y hy
  simp only [ringCov,const_mom _ _ (lt_of_le_of_lt hu hl),const_mom _ _ (lt_of_le_of_lt hu hj),
    and_self]

theorem propagate_zero {l j : ℕ} (hw : diameterLE W m) (hx : X ∈ locAlg W)
    (hl : m < l+1) (hj : m < j+1) {t : ℤ} (h : X t l = 0) (s : ℤ) : X s j = 0 := by
  have e := agree_finite (constant_agree (1/2) hw hj hl)
    ((locAlg W).mul_mem (loc_star hx) hx) s t
  apply square_faithful (n := fun _ => 1/2) (fun _ => ⟨by norm_num,by norm_num⟩)
  unfold square
  change ev _ (star (X s j) * X s j) = ev _ (star (X t l) * X t l) at e
  rw [e,h]
  simp [ev]

theorem same_iff {l : ℕ} (hw : diameterLE W m) (hx : X ∈ locAlg W) (hy : Y ∈ locAlg W)
    (hl : m < l+1) (t : ℤ) : Same X Y ↔ X t l = Y t l := by
  have he : X - Y ∈ locAlg W := by
    rw [sub_eq_add_neg,← neg_one_smul ℂ Y]
    exact (locAlg W).add_mem hx ((locAlg W).smul_mem hy (-1:ℂ))
  constructor
  · intro h
    obtain ⟨j,hj,hu⟩ := ((eventually_ge_atTop m).and h).exists
    exact sub_eq_zero.mp (propagate_zero hw he (by omega : m < j+1) hl (t:=0)
      (sub_eq_zero.mpr (hu 0)) t)
  · intro h
    filter_upwards [eventually_ge_atTop m] with j hj
    intro s
    exact sub_eq_zero.mp (propagate_zero hw he hl (by omega : m < j+1) (t:=t)
      (sub_eq_zero.mpr h) s)

theorem quartic_moment (h : available K) (a b : ℤ) :
    omega K (star (c a) * c a * (star (c b) * c b)) =
      K.1 0 * K.1 0 + K.1 (b-a) * (K.2 (a-b) - K.1 (a-b)) := by
  have E := omega_wick h [(true,a),(false,a),(true,b),(false,b)]
  simp [mon_cons,mon_nil,wick,firstPair,pair] at E
  rw [c_star,c_star,c,c,mul_assoc,E]

theorem site_nonscalar (x : ℤ) : ¬ Scalar (c x) := by
  rintro ⟨z,hz⟩
  obtain ⟨l,hl⟩ := hz.exists
  exact site_not_scalar ((x+0:ℤ) : Fin (l+1)) ⟨z,hl 0⟩

end PriceOfLocality.Chain
