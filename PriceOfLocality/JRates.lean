import PriceOfLocality.LT03

/-! The two different quantifier prefixes in Theorem 2.1. -/
noncomputable section
namespace PriceOfLocality.Joint
open Real Polynomial Set

def LowerRate (δ c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
    circValue m δ β ≤ exp (-((c-ε)*(log (β/m))^2))

def UpperRate (δ c : ℝ) : Prop :=
  ∀ A : ℝ, 2*c < A → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ),
    1 ≤ m → 0 < β → X ≤ log (β/m) → A*log (β/m) ≤ (m:ℝ) →
    exp (-((c+ε)*(log (β/m))^2)) ≤ circValue m δ β

def Construct (δ c A : ℝ) : Prop :=
  ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
    A*log (β/m) ≤ (m:ℝ) →
    ∃ q o : ℝ[X], PolFeasible m δ β q o ∧
      CircFeasible m δ β (gainRate q o) (lossRate q o) ∧
      circGap (gainRate q o) (lossRate q o) = gap q ∧
      exp (-(c*(log (β/m))^2)) ≤ gap q

theorem constructed_value {δ c A : ℝ} (h : Construct δ c A) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      A*log (β/m) ≤ (m:ℝ) →
      exp (-(c*(log (β/m))^2)) ≤ circValue m δ β := by
  obtain ⟨X,H⟩ := h
  refine ⟨X, fun m β hm hb hx ha => ?_⟩
  obtain ⟨q,o,_,hf,hg,he⟩ := H m β hm hb hx ha
  apply he.trans
  rw [← hg]
  exact (circValue_lub m δ β).1 (Set.mem_insert_of_mem _ ⟨_,_,hf,rfl⟩)

theorem log_squeeze {v c x ε : ℝ} (hx : 0 < x)
    (hl : v ≤ exp (-((c-ε)*x^2))) (hu : exp (-((c+ε)*x^2)) ≤ v) :
    0 < v ∧ |log (1/v)/x^2 - c| ≤ ε := by
  have hv := (exp_pos _).trans_le hu
  have l := log_le_log hv hl
  have u := log_le_log (exp_pos _) hu
  rw [log_exp] at l u
  rw [one_div, log_inv]
  refine ⟨hv,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < x^2)]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < x^2)]
    linarith

theorem uniform_limit {δ c : ℝ} (l : LowerRate δ c) (u : UpperRate δ c)
    {A ε : ℝ} (hA : 2*c < A) (he : 0 < ε) :
    ∃ X : ℝ, ∀ (m : ℕ) (β : ℝ), 1 ≤ m → 0 < β → X ≤ log (β/m) →
      A*log (β/m) ≤ (m:ℝ) → 0 < circValue m δ β ∧
      |log (1/circValue m δ β)/(log (β/m))^2 - c| ≤ ε := by
  obtain ⟨X,L⟩ := l ε he
  obtain ⟨Y,U⟩ := u A hA ε he
  refine ⟨max 1 (max X Y), fun m β hm hb hx ha => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx
  exact log_squeeze (zero_lt_one.trans_le h1) (L m β hm hb (max_le_iff.mp h2).1)
    (U m β hm hb (max_le_iff.mp h2).2 ha)

end PriceOfLocality.Joint
