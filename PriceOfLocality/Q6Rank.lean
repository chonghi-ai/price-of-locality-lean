import PriceOfLocality.Q6Diff

noncomputable section
namespace PriceOfLocality.Marginal
open RingCAR Matrix Finset
open scoped ComplexOrder
variable {k : ℕ}

theorem trace_move (ρ a b X : Op k) : ev (a * ρ * b) X = ev ρ (b * X * a) := by
  rw [ev,ev,mul_assoc a ρ,mul_assoc a,trace_mul_comm a]
  simp only [mul_assoc]

theorem rank_ev {ρ a : Op k} (hr : valid ρ) (ha : car a) (X : Op k) :
    ev ρ (grad (star a) (grad a X)) = ev (vacant (star a) ρ) X - ev (vacant a ρ) X := by
  let p := star a * a
  let q := a * star a
  have e : q = 1 - p := eq_sub_of_add_eq ha.2.2
  have evsum (A B : Op k) : ev (A+B) X = ev A X + ev B X := by simp [ev,add_mul]
  have sw {b : Op k} (hb : par b = -b) : ev ρ (b * par X * star b) = ev ρ (b*X*star b) := by
    rw [← observe hr (X := b * par X * star b),par_mul,par_mul,hb,par_par,par_star,hb,
      star_neg,neg_mul,neg_mul_neg]
  have eq : grad (star a) (grad a X) =
      p*X*p - q*X*q + a*par X*star a - star a * par X * a := by
    rw [grad,grad,RingCAR.deriv,RingCAR.deriv,par_sub,par_mul,par_mul,par_par,ha.1,e]
    have e' : a * star a = 1-p := e
    rw [sub_mul,mul_neg X a,neg_mul (X*a),mul_assoc X a,e']
    dsimp [p]
    noncomm_ring
  rw [eq,ev_sub,ev_add,ev_sub,sw ha.1,show ev ρ (star a*par X*a) = ev ρ (star a*X*a) by
    simpa only [star_star] using sw ha.starred.1,vacant,vacant,star_star,evsum,evsum,
    trace_move,trace_move,trace_move,trace_move]
  dsimp [p,q]
  ring

theorem rank_bound {ρ a X : Op k} (hr : valid ρ) (ha : car a) (hx : effect X) :
    |(ev ρ (grad (star a) (grad a X))).re| ≤ 1 := by
  rw [rank_ev hr ha,Complex.sub_re,abs_le]
  obtain ⟨h1,h2⟩ := interval_ev (vacant_valid ha hr) hx
  obtain ⟨g1,g2⟩ := interval_ev (vacant_valid ha.starred hr) hx
  constructor <;> linarith

theorem rank_expansion (u : Fin k → ℂ) (X : Op k) :
    grad (star (packet u)) (grad (packet u) X) =
      ∑ i, ∑ j, (u i * star (u j)) • grad (star (ann j)) (grad (ann i) X) := by
  have e (v : Fin k → ℂ) (a : Fin k → Op k) (Y : Op k) :
      grad (∑ j, v j • a j) Y = ∑ j, v j • grad (a j) Y := by
    simp only [grad,RingCAR.deriv,sum_mul,mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      ← sum_sub_distrib,smul_sub]
  have e' (b : Op k) (Y : Fin k → Op k) :
      grad b (∑ i, Y i) = ∑ i, grad b (Y i) := by
    simp only [grad,RingCAR.deriv,par,sum_mul,mul_sum,← sum_sub_distrib]
  rw [packet,e,e']
  apply sum_congr rfl
  intro i _
  rw [show ∀ b Y, grad b (u i • Y) = u i • grad b Y by
    intro b Y; simp only [grad,RingCAR.deriv,par_smul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]]
  simp only [star_sum,star_smul]
  rw [e (fun j => star (u j)) (fun j => star (ann j))]
  simp only [Finset.smul_sum,smul_smul]


end PriceOfLocality.Marginal
