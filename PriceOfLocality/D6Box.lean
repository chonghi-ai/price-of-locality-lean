import PriceOfLocality.FTrig
import PriceOfLocality.D1

/-! Finite Fourier amplitudes in coordinate boxes on the entire momentum torus.
The frequency labels may repeat. No hypothesis on the number of summands. -/
noncomputable section
namespace PriceOfLocality.Dim
open RingCAR Finset

abbrev Pt (D : ℕ) := Fin D → ℝ
abbrev Freq (D : ℕ) := Fin D → ℤ
variable {D : ℕ}

def phase (k : Freq D) (x : Pt D) : ℝ := ∑ j, x j * k j

def Box (l u : ℤ) (f : Pt D → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (k : ι → Freq D) (c : ι → ℂ),
    (∀ i j, l ≤ k i j ∧ k i j ≤ u) ∧ ∀ x, f x = ∑ i, c i * wave (phase (k i) x)

variable {l u l' u' : ℤ} {f g : Pt D → ℂ}

theorem Box.widen (hf : Box l u f) (hl : l' ≤ l) (hu : u ≤ u') : Box l' u' f := by
  obtain ⟨ι,fi,k,c,hk,he⟩ := hf
  exact ⟨ι,fi,k,c,fun i j => ⟨hl.trans (hk i j).1, (hk i j).2.trans hu⟩,he⟩

theorem Box.zero : Box l u (fun _ : Pt D => (0:ℂ)) :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, by simp⟩

theorem Box.mono (k : Freq D) (hk : ∀ j, l ≤ k j ∧ k j ≤ u) :
    Box l u (fun x => wave (phase k x)) :=
  ⟨Unit,inferInstance,fun _ => k,fun _ => 1,fun _ => hk, by simp⟩

theorem Box.const (z : ℂ) (hl : l ≤ 0) (hu : 0 ≤ u) : Box l u (fun _ : Pt D => z) :=
  ⟨Unit,inferInstance,fun _ => 0,fun _ => z,fun _ _ => ⟨hl,hu⟩,
    by simp [phase,wave]⟩

theorem Box.add (hf : Box l u f) (hg : Box l u g) : Box l u (fun x => f x + g x) := by
  obtain ⟨ι,fi,k,c,hk,he⟩ := hf
  obtain ⟨α,fa,r,b,hr,hb⟩ := hg
  refine ⟨ι ⊕ α,inferInstance,Sum.elim k r,Sum.elim c b,?_,fun x => ?_⟩
  · rintro (i|i)
    · exact hk i
    · exact hr i
  · dsimp only
    rw [he,hb,Fintype.sum_sum_type]
    rfl

theorem Box.scale (hf : Box l u f) (z : ℂ) : Box l u (fun x => z * f x) := by
  obtain ⟨ι,fi,k,c,hk,he⟩ := hf
  exact ⟨ι,fi,k,fun i => z*c i,hk, by simp only [he, mul_sum, mul_assoc, implies_true]⟩

theorem Box.mul (hf : Box l u f) (hg : Box l' u' g) :
    Box (l+l') (u+u') (fun x => f x * g x) := by
  obtain ⟨ι,fi,k,c,hk,he⟩ := hf
  obtain ⟨α,fa,r,b,hr,hb⟩ := hg
  refine ⟨ι × α,inferInstance,fun p => k p.1 + r p.2,fun p => c p.1*b p.2,
    fun p j => ⟨add_le_add (hk _ _).1 (hr _ _).1, add_le_add (hk _ _).2 (hr _ _).2⟩,
    fun x => ?_⟩
  dsimp only
  rw [he,hb,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [phase,Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,wave_add]
  ring

theorem Box.sum {ι : Type} (s : Finset ι) (a : ι → Pt D → ℂ)
    (ha : ∀ i ∈ s, Box l u (a i)) : Box l u (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Box.zero (l:=l) (u:=u) (D:=D))
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (ha i (mem_insert_self _ _)).add (ih (fun j hj => ha j (mem_insert_of_mem hj)))

theorem Box.shift {m : ℕ} (hf : Box l u f) (hw : u-l ≤ m) :
    ∃ g, Box 0 m g ∧ ∀ x, Complex.normSq (g x) = Complex.normSq (f x) := by
  let k : Freq D := fun _ => -l
  refine ⟨fun x => wave (phase k x)*f x, ?_, fun x => ?_⟩
  · exact ((Box.mono (l := -l) (u := -l) k (fun _ => ⟨le_rfl,le_rfl⟩)).mul hf).widen
      (by omega) (by omega)
  · rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq, wave,
      Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]

end PriceOfLocality.Dim
