import PriceOfLocality.C6Rate

/-! From stationarity of the total two-point action to pointwise balance.
The finite sum over jump types is taken before Fourier uniqueness. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter

def stationary₂ {ι : Type} [Fintype ι] (n : ℝ → ℝ) (H : Fam) (J : ι → Fam) : Prop :=
  ∀ a b : ℤ, action (dataK n) H J (two a b) = 0

def stationaryEven {ι : Type} [Fintype ι] (n : ℝ → ℝ) (H : Fam) (J : ι → Fam) : Prop :=
  ∀ X ∈ localAlg, EvenObs X → action (dataK n) H J X = 0

theorem eventually_win {X : Fam} (hx : X ∈ localAlg) :
    ∀ᶠ m : ℕ in atTop, tau (m:ℤ) X ∈ locAlg (win (2*m)) := by
  unfold localAlg locAlg at hx
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨a,_,rfl⟩ := h
    filter_upwards [eventually_ge_atTop a.2.natAbs] with m hm
    rw [show tau (m:ℤ) (gen a) = gen (a.1,a.2+m) by
      funext t l
      change atom ((m:ℤ)+t) a = atom t (a.1,a.2+m)
      simp only [atom,add_assoc]]
    exact gen_mem (by change 0 ≤ a.2+m ∧ a.2+m ≤ ((2*m:ℕ):ℤ);omega)
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Eventually.of_forall fun _ => (locAlg _).smul_mem (locAlg _).one_mem z
  | add x y _ _ a b =>
    filter_upwards [a,b] with m hm hn
    exact (locAlg _).add_mem hm hn
  | mul x y _ _ a b =>
    filter_upwards [a,b] with m hm hn
    exact (locAlg _).mul_mem hm hn

theorem scalar_from_shift {X : Fam} {s : ℤ} (h : Scalar (tau s X)) : Scalar X := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  filter_upwards [hz] with l hl
  intro t
  simpa only [tau,add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,
    add_sub_assoc,Pi.smul_apply,Pi.one_apply] using hl (t-s)

variable {ι : Type} [Fintype ι] {n : ℝ → ℝ} {J : ι → Fam} {H : Fam} {m : ℕ}

theorem stationaryEven.twoPoint (hs : stationaryEven n H J) : stationary₂ n H J :=
  fun a b => hs _ (two_mem a b) (two_even a b)

theorem stationary₂.shift (hs : stationary₂ n H J) (s : ℤ) :
    stationary₂ n H (fun i => tau s (J i)) := by
  intro a b
  simpa only [action,averaged_shift] using hs a b

def gainAll (m : ℕ) (n : ℝ → ℝ) (J : ι → Fam) (x : ℝ) := ∑ i, G m n (J i) x
def lossAll (m : ℕ) (n : ℝ → ℝ) (J : ι → Fam) (x : ℝ) := ∑ i, Λ m n (J i) x

theorem total_rates (hn : symbol n) (hj : ∀ i, J i ∈ locAlg (win m)) :
    Trig m (gainAll m n J) ∧ Trig m (lossAll m n J) ∧
    (∀ x, 0 ≤ gainAll m n J x) ∧ (∀ x, 0 ≤ lossAll m n J x) :=
  ⟨trig_finite _ _ (fun i => (chain_rates hn (hj i)).1),
    trig_finite _ _ (fun i => (chain_rates hn (hj i)).2.1),
    fun x => sum_nonneg (fun i _ => (chain_rates hn (hj i)).2.2.1 x),
    fun x => sum_nonneg (fun i _ => (chain_rates hn (hj i)).2.2.2 x)⟩

theorem sum_fluxN {N : ℕ} (p : Fin N → ℝ) (d : ℤ) :
    fMom (fluxN p (gainAll m n J) (lossAll m n J)) d =
      ∑ i, fMom (fluxN p (G m n (J i)) (Λ m n (J i))) d := by
  simp only [fMom,fluxN,gainAll,lossAll,sum_mul,← sum_sub_distrib,Complex.ofReal_sum]
  rw [sum_comm]
  exact mul_sum _ _ _

theorem balance_coeff (hn : symbol n) (hh : H ∈ localAlg) (hj : ∀ i, J i ∈ locAlg (win m))
    (hs : stationary₂ n H J) (d : ℤ) :
    four (flux n (gainAll m n J) (lossAll m n J)) d = 0 := by
  have h : ∀ᶠ q in large, ∀ i, S (dataK n) (J i) d =
      fMom (fluxN (corr n q) (G m n (J i)) (Λ m n (J i))) d :=
    eventually_all.mpr fun i => S_exact hn (hj i) d
  obtain ⟨hg,hl,_⟩ := total_rates hn hj
  obtain ⟨q,hq,he⟩ := exists_large (h.and (flux_exact hn hg hl d))
  have hz (i : ι) : averaged true (dataK n) (J i) (two 0 d) =
      fMom (fluxN (corr n q) (G m n (J i)) (Λ m n (J i))) d := by
    rw [pair_average_D (symbol_available hn) (loc_le _ (hj i)),sub_zero,hq]
  rw [← he,sum_fluxN]
  simpa only [action,hamiltonian_zero hn hh,mul_zero,zero_add,hz] using hs 0 d

theorem chain_balance (hn : interior n) (hh : H ∈ localAlg) (hj : ∀ i, J i ∈ locAlg (win m))
    (hs : stationary₂ n H J) (x : ℝ) :
    n x*(gainAll m n J x + lossAll m n J x) = gainAll m n J x := by
  obtain ⟨hg,hl,_⟩ := total_rates hn.symb hj
  have h := four_unique (flux_per hn.1 hg.periodic hl.periodic)
    (flux_cont hn.2.1 hg.continuous hl.continuous) (balance_coeff hn.symb hh hj hs) x
  unfold flux at h
  linarith

theorem zero_total_scalar (hn : interior n) (hj : ∀ i, J i ∈ locAlg (win m))
    (hz : ∀ x, gainAll m n J x + lossAll m n J x = 0) (i : ι) : Scalar (J i) := by
  obtain ⟨_,_,hg,hl⟩ := total_rates hn.symb hj
  have a (x : ℝ) : gainAll m n J x = 0 := by linarith [hg x,hl x,hz x]
  have b (x : ℝ) : lossAll m n J x = 0 := by linarith [hg x,hl x,hz x]
  apply vanish_scalar hn (hj i)
  · exact fun x => (sum_eq_zero_iff_of_nonneg fun j _ =>
      (chain_rates hn.symb (hj j)).2.2.1 x).mp (a x) i (mem_univ i)
  · exact fun x => (sum_eq_zero_iff_of_nonneg fun j _ =>
      (chain_rates hn.symb (hj j)).2.2.2 x).mp (b x) i (mem_univ i)

end PriceOfLocality.Chain
