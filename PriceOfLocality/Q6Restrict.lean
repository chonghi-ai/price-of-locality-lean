import PriceOfLocality.Q6Bounds
import PriceOfLocality.C6Word

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

open Chain

abbrev Letter (k : ℕ) := Bool × Fin k
def label (x : Fin k → ℤ) (a : Letter k) : Atom := (a.1,x a.2)
def restrictC (K : Cov) (x : Fin k → ℤ) : Mat k := of fun i j => K.1 (x j - x i)
def localWord (w : List (Letter k)) : Op k := (w.map fun a => mode a.1 a.2).prod
def contracted (C : Mat k) (a : Letter k) := ∑ j, con C a.1 a.2 j • mode a.1 j

theorem gauss_step {ρ : Op k} {C : Mat k} (h : gaussian C ρ) (a : Letter k) (X : Op k) :
    ev ρ (mode a.1 a.2 * X) = ev ρ (grad (contracted C a) X) := by
  rw [h.2]
  simp only [contracted,grad,RingCAR.deriv,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,← sum_sub_distrib,← smul_sub,ev_sum,ev_smul]

def distinct (K : Cov) (x : Fin k → ℤ) :=
  ∀ i j, K.2 (x i - x j) = if i = j then 1 else 0

theorem contracted_pair {K : Cov} {x : Fin k → ℤ} (hh : distinct K x) (a b : Letter k) :
    contracted (restrictC K x) a * mode b.1 b.2 +
      mode b.1 b.2 * contracted (restrictC K x) a =
      pair K (label x a) (label x b) • (1 : Op k) := by
  rw [contracted,Finset.sum_mul,Finset.mul_sum,← sum_add_distrib]
  simp only [Matrix.smul_mul,Matrix.mul_smul,← smul_add,mode_anti]
  rw [sum_eq_single b.2]
  · by_cases h : b.1 = a.1
    · simp [h,pair,label]
    simp only [ne_eq,h,not_false_eq_true,and_self,ite_true,con,restrictC,of_apply,
      pair,label,hh a.2 b.2,if_neg (Ne.symm h)]
  · intro j _ hj
    simp [hj]
  simp

theorem restricted_wick {K : Cov} {x : Fin k → ℤ} (hh : distinct K x)
    {ρ : Op k} (h : gaussian (restrictC K x) ρ) (n : ℕ)
    (w : List (Letter k)) (hw : w.length ≤ n) :
    ev ρ (localWord w) = wick K n (w.map (label x)) := by
  have lw (a : Letter k) (s : List (Letter k)) :
      localWord (a::s) = mode a.1 a.2 * localWord s := rfl
  have app (p s : List (Letter k)) : localWord (p++s) = localWord p * localWord s := by
    simp [localWord]
  have nil : localWord (k:=k) [] = 1 := rfl
  induction n generalizing w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw),nil,ev,mul_one,h.1.2.1,wick]
  | succ n ih =>
    cases w with
    | nil => simp [nil,wick,ev,h.1.2.1]
    | cons a s =>
      let A := contracted (restrictC K x) a
      have H (p : List (Letter k)) (hp : p.length+s.length ≤ n) :
          ev ρ (localWord p * grad A (localWord s)) =
            firstPair K (wick K n) (label x a) (p.map (label x)) (s.map (label x)) := by
        clear hw
        induction s generalizing p with
        | nil => simp [firstPair,nil,grad,RingCAR.deriv,par_one,ev]
        | cons b s hs =>
          have h1 : (p++s).length ≤ n := by simp at hp ⊢; omega
          have h2 : (p++[b]).length + s.length ≤ n := by simp at hp ⊢; omega
          rw [lw,grad_left (par_mode b.1 b.2) (contracted_pair hh a b),mul_sub,Matrix.mul_smul,
            ev_sub,ev_smul,← app,ih (p++s) h1,List.map_cons,firstPair]
          have eq := hs (p++[b]) h2
          rw [app,lw,nil,mul_one,mul_assoc,List.map_append,List.map_singleton] at eq
          rw [List.map_append,eq]
      rw [lw,gauss_step h a,List.map_cons,wick]
      simpa only [nil,List.map_nil,one_mul] using H [] (by simpa using hw)

theorem restrict_exists {K : Cov} {x : Fin k → ℤ} (hh : distinct K x)
    (hc : admissible (restrictC K x)) :
    ∃ ρ, gaussian (restrictC K x) ρ ∧ ∀ w : List (Letter k),
      ev ρ (localWord w) = wick K w.length (w.map (label x)) := by
  obtain ⟨ρ,hρ⟩ := gaussian_exists hc
  exact ⟨ρ,hρ,fun w => restricted_wick hh hρ _ _ le_rfl⟩


end PriceOfLocality.Marginal
