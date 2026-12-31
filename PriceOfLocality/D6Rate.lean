import PriceOfLocality.D6Box

/-! A rate with at most K finite amplitudes per site. Sums concatenate the
families. Products take one pair of amplitudes at a time. -/
noncomputable section
namespace PriceOfLocality.Dim
open Finset RingCAR Real
variable {D m n K L : ℕ} {u v : Pt D → ℝ} {f : Pt D → ℂ}

def Rate (m K : ℕ) (u : Pt D → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Pt D → ℂ),
    Fintype.card ι ≤ K ∧ (∀ i, Box 0 m (a i)) ∧ ∀ x, u x = ∑ i, Complex.normSq (a i x)

theorem Rate.mono (hu : Rate m K u) (hm : m ≤ n) (hK : K ≤ L) : Rate n L u := by
  obtain ⟨ι,fi,a,hk,ha,he⟩ := hu
  exact ⟨ι,fi,a,hk.trans hK,fun i => (ha i).widen le_rfl (by exact_mod_cast hm),he⟩

theorem Rate.nonneg (hu : Rate m K u) (x : Pt D) : 0 ≤ u x := by
  obtain ⟨_,_,_,_,_,he⟩ := hu
  rw [he]
  exact sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem Rate.add (hu : Rate m K u) (hv : Rate m L v) :
    Rate m (K+L) (fun x => u x + v x) := by
  obtain ⟨ι,fi,a,hk,ha,he⟩ := hu
  obtain ⟨α,fa,b,hl,hb,hf⟩ := hv
  refine ⟨ι ⊕ α,inferInstance,Sum.elim a b,?_,?_,?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hk hl
  · rintro (i|i)
    · exact ha i
    · exact hb i
  · simp only [he,hf,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,implies_true]

theorem Rate.mul (hu : Rate m K u) (hv : Rate n L v) :
    Rate (m+n) (K*L) (fun x => u x * v x) := by
  obtain ⟨ι,fi,a,hk,ha,he⟩ := hu
  obtain ⟨α,fa,b,hl,hb,hf⟩ := hv
  refine ⟨ι × α,inferInstance,fun p x => a p.1 x*b p.2 x,?_,fun p => ?_,?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul hk hl
  · simpa only [zero_add, Nat.cast_add] using (ha p.1).mul (hb p.2)
  · simp only [he,hf,Fintype.sum_prod_type,Complex.normSq_mul,sum_mul,mul_sum]
    intro x
    exact sum_comm

theorem Rate.single {l r : ℤ} (hf : Box l r f) (hw : r-l ≤ m) :
    Rate m 1 (fun x => Complex.normSq (f x)) := by
  obtain ⟨g,hg,he⟩ := hf.shift hw
  exact ⟨Unit,inferInstance,fun _ => g,by simp,fun _ => hg,by simp [he]⟩

theorem Box.continuous {l r : ℤ} (hf : Box l r f) : Continuous f := by
  obtain ⟨ι,fi,k,c,_,he⟩ := hf
  rw [funext he]
  unfold wave phase
  fun_prop

theorem Rate.continuous (hu : Rate m K u) : Continuous u := by
  obtain ⟨ι,fi,a,_,ha,he⟩ := hu
  rw [funext he]
  exact continuous_finset_sum _ (fun i _ => Complex.continuous_normSq.comp (ha i).continuous)

def reduce (x : Pt D) : Pt D := fun i => x i - ⌊x i/(2*π)⌋ * (2*π)

theorem reduce_mem (x : Pt D) : reduce x ∈ Set.Icc (0:Pt D) (fun _ => 2*π) := by
  constructor
  · intro i
    exact sub_nonneg.mpr ((le_div_iff₀ two_pi_pos).mp (Int.floor_le (x i/(2*π))))
  · intro i
    have ht := (div_lt_iff₀ two_pi_pos).mp (Int.lt_floor_add_one (x i/(2*π)))
    change x i - ⌊x i/(2*π)⌋ * (2*π) ≤ 2*π
    linarith

theorem wave_period (k : Freq D) (x : Pt D) : wave (phase k (reduce x)) = wave (phase k x) := by
  let n : ℤ := -∑ i, ⌊x i/(2*π)⌋ * k i
  have he : phase k (reduce x) = phase k x + n*(2*π) := by
    simp only [phase,reduce,n,Int.cast_neg,Int.cast_sum,Int.cast_mul,neg_mul,← sum_neg_distrib,
      sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hw : wave (n*(2*π)) = 1 := by
    simp only [wave,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,mul_assoc]
    simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
  rw [he,wave_add,hw,mul_one]

theorem Box.periodic {l r : ℤ} (hf : Box l r f) (x : Pt D) : f (reduce x) = f x := by
  obtain ⟨_,_,_,_,_,he⟩ := hf
  simp only [he,wave_period]

theorem Rate.periodic (hu : Rate m K u) (x : Pt D) : u (reduce x) = u x := by
  obtain ⟨_,_,_,_,ha,he⟩ := hu
  simp only [he,fun i => (ha i).periodic x]

end PriceOfLocality.Dim
