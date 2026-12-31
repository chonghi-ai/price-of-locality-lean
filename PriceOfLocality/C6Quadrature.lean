import PriceOfLocality.C6Faith

/-! Exact quadrature for every trigonometric test against bounded measurable
symbols, and stability under multiplication in the absolutely summable case. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Real Topology MeasureTheory

abbrev Grid := ∀ q : ℕ × ℕ, Fin (q.2+1) → ℝ

def weighted (n : ℝ → ℝ) (f : ℝ → ℂ) (d : ℤ) :=
  ((2*π:ℝ):ℂ)⁻¹ * ∫ x in -π..π, f x * ((n x:ℂ)*charW d x)

def weightedN {N : ℕ} (p : Fin N → ℝ) (f : ℝ → ℂ) (d : ℤ) :=
  (N:ℂ)⁻¹ * ∑ i, f (angle i) * ((p i:ℂ)*charW d (angle i))

def exactGrid (n : ℝ → ℝ) (p : Grid) : Prop :=
  ∀ d, ∀ᶠ q in large, fMom (p q) d = four n d

def test (n : ℝ → ℝ) (p : Grid) (f : ℝ → ℂ) : Prop :=
  Continuous f ∧ (∀ d, ∀ᶠ q in large, weightedN (p q) f d = weighted n f d) ∧
  (Summable (four n) → Summable (weighted n f))

variable {n : ℝ → ℝ} {p : Grid} {f g : ℝ → ℂ}

theorem weighted_int (hn : symbol n) (hf : Continuous f) (d : ℤ) :
    IntervalIntegrable (fun x => f x * ((n x:ℂ)*charW d x)) volume (-π) π :=
  (int_mom hn d _ _).continuousOn_mul hf.continuousOn

theorem grid_corr (hn : symbol n) : exactGrid n (corr n) :=
  fun d => (exact_band hn d.natAbs).mono fun _ hq => (hq d le_rfl).1

theorem symbol_one : symbol (fun _ => 1) :=
  ⟨fun _ => rfl,aemeasurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem four_one (d : ℤ) : four (fun _ => 1) d = if d = 0 then 1 else 0 := by
  apply tendsto_nhds_unique (cell_converges symbol_one d)
  apply (one_converges d).congr'
  refine Eventually.of_forall fun l => ?_
  dsimp only
  congr 1
  funext i
  exact (Set.mem_Icc.mp (cell_bounds symbol_one (a:=1) (b:=1)
    (fun _ => ⟨le_rfl,le_rfl⟩) i)).1.antisymm (cell_mem symbol_one i).2

theorem grid_one : exactGrid (fun _ => 1) (fun _ _ => 1) := by
  intro d
  rw [four_one]
  exact (ring_large d.natAbs).mono fun _ hq => mom_one_small hq

theorem test_char (hp : exactGrid n p) (k : ℤ) : test n p (charW k) := by
  have e (d : ℤ) (x a : ℝ) : charW k x * ((a:ℂ)*charW d x) = (a:ℂ)*charW (k+d) x :=
    by rw [charW_add,mul_left_comm]
  have hw : weighted n (charW k) = fun d => four n (k+d) := by
    funext d
    simp only [weighted,e,four]
  refine ⟨char_cont _,fun d => ?_,fun hs => ?_⟩
  · simp only [weightedN,e,hw]
    exact hp (k+d)
  · rw [hw]
    exact hs.comp_injective (add_right_injective k)

theorem test.add (hn : symbol n) (hf : test n p f) (hg : test n p g) :
    test n p (fun x => f x + g x) := by
  have e : weighted n (fun x => f x+g x) = fun d => weighted n f d + weighted n g d := by
    funext d
    simp only [weighted,add_mul,intervalIntegral.integral_add
      (weighted_int hn hf.1 d) (weighted_int hn hg.1 d),mul_add]
  refine ⟨hf.1.add hg.1,fun d => ?_,fun hs => ?_⟩
  · filter_upwards [hf.2.1 d,hg.2.1 d] with q hq hq'
    simp only [e,← hq,← hq']
    simp only [weightedN,add_mul,sum_add_distrib,mul_add]
  · rw [e]
    exact (hf.2.2 hs).add (hg.2.2 hs)

theorem test.scale (hf : test n p f) (z : ℂ) : test n p (fun x => z*f x) := by
  have e : weighted n (fun x => z*f x) = fun d => z*weighted n f d := by
    funext d
    simp only [weighted,mul_assoc,intervalIntegral.integral_const_mul]
    ring
  refine ⟨continuous_const.mul hf.1,fun d => ?_,fun hs => ?_⟩
  · filter_upwards [hf.2.1 d] with q hq
    simp only [e,← hq]
    simp only [weightedN,mul_assoc,← mul_sum]
    ring
  · rw [e]
    exact (hf.2.2 hs).mul_left z

theorem char_cos (k : ℕ) (x : ℝ) :
    (Real.cos (k*x):ℂ) = (1/2:ℂ) * (charW k x + charW (-(k:ℤ)) x) := by
  rw [Complex.ofReal_cos,Complex.cos,charW,charW,wave,wave]
  simp only [Int.cast_natCast,Int.cast_neg,neg_mul,mul_comm x,Complex.ofReal_neg]
  ring

theorem char_sin (k : ℕ) (x : ℝ) :
    (Real.sin (k*x):ℂ) = (Complex.I/2) * (charW (-(k:ℤ)) x + (-1:ℂ)*charW k x) := by
  rw [Complex.ofReal_sin,Complex.sin,charW,charW,wave,wave]
  simp only [Int.cast_natCast,Int.cast_neg,neg_mul,mul_comm x,Complex.ofReal_neg]
  ring

theorem test_trig (hn : symbol n) (hp : exactGrid n p) {m : ℕ} {u : ℝ → ℝ} (hu : Trig m u) :
    test n p (fun x => (u x:ℂ)) := by
  induction hu with
  | cos k _ =>
    simp only [char_cos]
    exact (test.add hn (test_char hp _) (test_char hp _)).scale _
  | sin k _ =>
    simp only [char_sin]
    exact (test.add hn (test_char hp _) ((test_char hp _).scale _)).scale _
  | add _ _ a b =>
    simp only [Complex.ofReal_add]
    exact test.add hn a b
  | scale _ z a =>
    simp only [Complex.ofReal_mul]
    exact a.scale _

end PriceOfLocality.Chain
