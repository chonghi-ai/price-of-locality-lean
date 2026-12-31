import PriceOfLocality.C6Pair

/-! Wick moments, continuous and depending on only finitely many two-point data. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Fin.CommRing

def firstPair (K : Cov) (f : List Atom → ℂ) (a : Atom) (p : List Atom) :
    List Atom → ℂ
  | [] => 0
  | b::s => pair K a b * f (p++s) - firstPair K f a (p++[b]) s

def wick (K : Cov) : ℕ → List Atom → ℂ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, a::s => firstPair K (wick K k) a [] s

def finiteDep (f : Cov → ℂ) : Prop :=
  Continuous f ∧ ∃ m : ℕ, ∀ K L : Cov,
    (∀ d : ℤ, d.natAbs ≤ m → K.1 d = L.1 d ∧ K.2 d = L.2 d) → f K = f L

theorem dep_const (r : ℂ) : finiteDep (fun _ => r) :=
  ⟨continuous_const,0,fun _ _ _ => rfl⟩

theorem dep_comp {f g : Cov → ℂ} (hf : finiteDep f) (hg : finiteDep g) (h : ℂ → ℂ → ℂ)
    (hc : Continuous (fun K => h (f K) (g K))) : finiteDep (fun K => h (f K) (g K)) := by
  obtain ⟨_,m,H⟩ := hf
  obtain ⟨_,n,J⟩ := hg
  exact ⟨hc,max m n,fun K L e => congrArg₂ h
    (H K L fun d hd => e d (hd.trans (le_max_left m n)))
    (J K L fun d hd => e d (hd.trans (le_max_right m n)))⟩

theorem dep_add {f g : Cov → ℂ} (hf : finiteDep f) (hg : finiteDep g) :
    finiteDep (fun K => f K + g K) := dep_comp hf hg (· + ·) (hf.1.add hg.1)

theorem dep_sub {f g : Cov → ℂ} (hf : finiteDep f) (hg : finiteDep g) :
    finiteDep (fun K => f K - g K) := dep_comp hf hg (· - ·) (hf.1.sub hg.1)

theorem dep_mul {f g : Cov → ℂ} (hf : finiteDep f) (hg : finiteDep g) :
    finiteDep (fun K => f K * g K) := dep_comp hf hg (· * ·) (hf.1.mul hg.1)

theorem dep_pair (a b : Atom) : finiteDep (fun K => pair K a b) := by
  unfold pair
  by_cases h : a.1 = b.1
  · simp only [if_pos h]
    exact dep_const 0
  simp only [if_neg h]
  by_cases hc : a.1 = true
  · simp only [if_pos hc]
    exact ⟨(continuous_apply _).comp continuous_fst,(b.2-a.2).natAbs,fun _ _ e => (e _ le_rfl).1⟩
  simp only [if_neg hc]
  refine ⟨((continuous_apply _).comp continuous_snd).sub
    ((continuous_apply _).comp continuous_fst), (a.2-b.2).natAbs,?_⟩
  intro _ _ e
  dsimp only
  rw [(e _ le_rfl).1,(e _ le_rfl).2]

theorem dep_wick (k : ℕ) (w : List Atom) : finiteDep (fun K => wick K k w) := by
  induction k generalizing w with
  | zero => exact dep_const 1
  | succ k ih =>
    cases w with
    | nil => exact dep_const 1
    | cons a s =>
      suffices ∀ p : List Atom, finiteDep (fun K => firstPair K (wick K k) a p s) from this []
      induction s with
      | nil => exact fun _ => dep_const _
      | cons b s js =>
        intro p
        exact dep_sub (dep_mul (dep_pair a b) (ih (p++s))) (js (p++[b]))

variable {N : ℕ} [NeZero N]

def atom (t : ℤ) (a : Atom) : Op N := op a.1 ((a.2+t : ℤ) : Fin N)
def word (t : ℤ) (w : List Atom) : Op N := (w.map (atom t)).prod

theorem word_nil (t : ℤ) : word (N := N) t [] = 1 := rfl

theorem word_cons (t : ℤ) (a : Atom) (w : List Atom) :
    word (N := N) t (a::w) = atom t a * word t w := rfl

theorem word_app (t : ℤ) (u v : List Atom) :
    word (N := N) t (u++v) = word t u * word t v := by simp [word]

theorem wick_finite (n : Fin N → ℝ) (t : ℤ) (k : ℕ) (w : List Atom) (hw : w.length ≤ k) :
    ev (density n) (word t w) = wick (ringCov n) k w := by
  induction k generalizing w with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst w
    simp [wick,word_nil,ev,trace_density]
  | succ k ih =>
    cases w with
    | nil => simp [wick,word_nil,ev,trace_density]
    | cons a s =>
      let A := contraction n a.1 ((a.2+t : ℤ) : Fin N)
      have H (p : List Atom) (hp : p.length + s.length ≤ k) :
          ev (density n) (word t p * deriv A (word t s)) =
            firstPair (ringCov n) (wick (ringCov n) k) a p s := by
        clear hw
        induction s generalizing p with
        | nil => simp [firstPair,word_nil,deriv,par_one,ev]
        | cons b s hs =>
          have h1 : (p++s).length ≤ k := by simp only [List.length_append]; simp at hp; omega
          have h2 : (p++[b]).length + s.length ≤ k := by
            simp only [List.length_append,List.length_cons,List.length_nil]
            simp at hp
            omega
          rw [word_cons,show deriv A (atom t b * word t s) =
            ev (density n) (atom t a * atom t b) • word t s - atom t b * deriv A (word t s)
              from wick_step n _ _ _ _ _,mul_sub,mul_smul_comm,ev_sub,ev_smul,← word_app,
              ih (p++s) h1, firstPair,← hs (p++[b]) h2,word_app,word_cons,word_nil,mul_one,
              mul_assoc,atom,atom,op_pair]
      rw [word_cons,atom,wick_left,wick]
      simpa only [word_nil,one_mul] using H [] (by simpa using hw)

end PriceOfLocality.Chain
