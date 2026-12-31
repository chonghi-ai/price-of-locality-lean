import PriceOfLocality.Batch02

/-! Theorem 4.3. After the reflection average has been written in t = cos κ,
the particle–hole involution exchanges gain and loss and sends t to -t.
These formulas use no division by the rate, even at a zero floor. -/

noncomputable section
namespace PriceOfLocality

open Polynomial

variable {m : ℕ} {δ β r : ℝ} {a b : Polynomial ℝ}

/-- Gain after averaging with the particle–hole image. -/
def phGain (a b : Polynomial ℝ) : Polynomial ℝ :=
  C (1 / 2 : ℝ) * (a + b.comp (-X))

/-- Loss after averaging, the reflected gain. -/
def phLoss (a b : Polynomial ℝ) : Polynomial ℝ :=
  (phGain a b).comp (-X)

def phQ (a b : Polynomial ℝ) : Polynomial ℝ := phGain a b + phLoss a b

def phO (a b : Polynomial ℝ) : Polynomial ℝ :=
  C (1 / 2 : ℝ) * (phLoss a b - phGain a b)

theorem phGain_eval (a b : Polynomial ℝ) (t : ℝ) :
    (phGain a b).eval t = (a.eval t + b.eval (-t)) / 2 := by
  simp only [phGain, eval_mul, eval_C, eval_add, eval_comp, eval_neg, eval_X]
  ring

theorem phLoss_eval (a b : Polynomial ℝ) (t : ℝ) :
    (phLoss a b).eval t = (phGain a b).eval (-t) := by
  rw [phLoss, eval_comp, eval_neg, eval_X]

theorem phQ_eval (a b : Polynomial ℝ) (t : ℝ) :
    (phQ a b).eval t = (phGain a b).eval t + (phGain a b).eval (-t) := by
  rw [phQ, eval_add, phLoss_eval]

theorem phO_eval (a b : Polynomial ℝ) (t : ℝ) :
    (phO a b).eval t = ((phGain a b).eval (-t) - (phGain a b).eval t) / 2 := by
  rw [phO, eval_mul, eval_C, eval_sub, phLoss_eval]
  ring

theorem ph_degrees (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) :
    (phGain a b).natDegree ≤ m ∧ (phLoss a b).natDegree ≤ m ∧
    (phQ a b).natDegree ≤ m ∧ (phO a b).natDegree ≤ m := by
  have href (p : Polynomial ℝ) (hp : p.natDegree ≤ m) :
      (p.comp (-X)).natDegree ≤ m :=
    natDegree_comp_le.trans (by simpa using hp)
  have hP : (phGain a b).natDegree ≤ m :=
    (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ha (href b hb)))
  have hQ : (phLoss a b).natDegree ≤ m := href _ hP
  exact ⟨hP, hQ, (natDegree_add_le _ _).trans (max_le hP hQ),
    (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le hQ hP))⟩

/-- Both residual bounds are used, with opposite signs at t and -t. -/
theorem particleHole_feasible
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hr : 0 ≤ r)
    (h : ∀ t ∈ band, 0 ≤ a.eval t ∧ 0 ≤ b.eval t ∧
      r ≤ a.eval t + b.eval t ∧ a.eval t + b.eval t ≤ 1 ∧
      |a.eval t - (1 / 2 - target β t) * (a.eval t + b.eval t)| ≤ δ * (a.eval t + b.eval t)) :
    LPFeasible m δ β (phQ a b) (phO a b) r := by
  have hn (t : ℝ) (ht : t ∈ band) : -t ∈ band :=
    ⟨neg_le_neg ht.2, by simpa using neg_le_neg ht.1⟩
  obtain ⟨_, _, hq, ho⟩ := ph_degrees ha hb
  refine ⟨⟨hq, ho, ?_, ?_, ?_⟩, hr, ?_, ?_, ?_⟩
  · intro t
    rw [phQ_eval, phQ_eval, neg_neg, add_comm]
  · intro t
    rw [phO_eval, phO_eval, neg_neg]
    ring
  · intro t ht
    obtain ⟨ha₁, hb₁, _⟩ := h t ht
    obtain ⟨ha₂, hb₂, _⟩ := h (-t) (hn t ht)
    rw [phQ_eval, phO_eval, phGain_eval, phGain_eval, neg_neg]
    apply abs_le.mpr
    constructor <;> linarith only [ha₁, hb₁, ha₂, hb₂]
  · intro t ht
    rw [phQ_eval, phGain_eval, phGain_eval, neg_neg]
    linarith only [(h t ht).2.2.1, (h (-t) (hn t ht)).2.2.1]
  · intro t ht
    rw [phQ_eval, phGain_eval, phGain_eval, neg_neg]
    linarith only [(h t ht).2.2.2.1, (h (-t) (hn t ht)).2.2.2.1]
  · intro t ht
    have he₁ := (h t ht).2.2.2.2
    have he₂ := (h (-t) (hn t ht)).2.2.2.2
    have hodd : target β (-t) = -target β t := by
      rw [target, target, mul_neg, Real.tanh_neg, mul_neg]
    rw [hodd] at he₂
    rw [phO_eval, phQ_eval, phGain_eval, phGain_eval, neg_neg]
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp he₁).2, (abs_le.mp he₂).1]
    · linarith only [(abs_le.mp he₁).1, (abs_le.mp he₂).2]

theorem particleHoleLP
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hr : 0 ≤ r)
    (h : ∀ t ∈ band, 0 ≤ a.eval t ∧ 0 ≤ b.eval t ∧
      r ≤ a.eval t + b.eval t ∧ a.eval t + b.eval t ≤ 1 ∧
      |a.eval t - (1 / 2 - target β t) * (a.eval t + b.eval t)| ≤ δ * (a.eval t + b.eval t)) :
    ∃ q o, LPFeasible m δ β q o r :=
  ⟨_, _, particleHole_feasible ha hb hr h⟩

end PriceOfLocality
