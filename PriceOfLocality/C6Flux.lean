import PriceOfLocality.C6Quadrature

/-! The Fourier coefficients of the net gain against an arbitrary measurable
symbol can be computed exactly by the low-frequency interpolants. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real MeasureTheory Finset Filter

def flux (n g l : ℝ → ℝ) (x : ℝ) := g x*(1-n x)-l x*n x
def fluxN {N : ℕ} (p : Fin N → ℝ) (g l : ℝ → ℝ) (i : Fin N) :=
  g (angle i)*(1-p i)-l (angle i)*p i

variable {n g l : ℝ → ℝ} {m : ℕ}

theorem flux_cont (hn : Continuous n) (hg : Continuous g) (hl : Continuous l) :
    Continuous (flux n g l) := (hg.mul (continuous_const.sub hn)).sub (hl.mul hn)

theorem flux_per (hn : Function.Periodic n (2*π)) (hg : Function.Periodic g (2*π))
    (hl : Function.Periodic l (2*π)) : Function.Periodic (flux n g l) (2*π) := by
  intro x
  simp only [flux,hn x,hg x,hl x]

theorem flux_mul (p u v : ℝ) (z : ℂ) :
    ((u*(1-p)-v*p:ℝ):ℂ)*z = (u:ℂ)*((1:ℝ) * z) - ((u+v:ℝ):ℂ)*((p:ℂ)*z) := by
  push_cast
  ring

theorem flux_split (hn : symbol n) (hg : Continuous g) (hl : Continuous l) :
    four (flux n g l) = fun d =>
      weighted (fun _ => 1) (fun x => (g x:ℂ)) d -
        weighted n (fun x => ((g x+l x:ℝ):ℂ)) d := by
  funext d
  simp only [four,flux,flux_mul,weighted]
  rw [intervalIntegral.integral_sub (weighted_int (f:=fun x => (g x:ℂ)) symbol_one (Complex.continuous_ofReal.comp hg) d)
    (weighted_int (f:=fun x => ((g x+l x:ℝ):ℂ)) hn (Complex.continuous_ofReal.comp (hg.add hl)) d),mul_sub]

theorem fluxN_split {N : ℕ} (p : Fin N → ℝ) (g l : ℝ → ℝ) (d : ℤ) :
    fMom (fluxN p g l) d =
      weightedN (fun _ : Fin N => 1) (fun x => (g x:ℂ)) d -
        weightedN p (fun x => ((g x+l x:ℝ):ℂ)) d := by
  simp only [fMom,fluxN,flux_mul,weightedN,sum_sub_distrib]
  rw [mul_sub]

theorem flux_exact (hn : symbol n) (hg : Trig m g) (hl : Trig m l) (d : ℤ) :
    ∀ᶠ q in large, fMom (fluxN (corr n q) g l) d = four (flux n g l) d := by
  have h := test_trig symbol_one grid_one hg
  have e := test_trig hn (grid_corr hn) (hg.add hl)
  filter_upwards [h.2.1 d,e.2.1 d] with q hq eq
  rw [fluxN_split,flux_split hn hg.continuous hl.continuous,hq,eq]

theorem flux_summable (hn : symbol n) (hg : Trig m g) (hl : Trig m l)
    (hs : Summable (four n)) : Summable (four (flux n g l)) := by
  rw [flux_split hn hg.continuous hl.continuous]
  have h : Summable (four (fun _ => 1)) := by
    apply summable_of_ne_finset_zero (s:={0})
    intro d hd
    rw [four_one,if_neg (by simpa using hd)]
  exact ((test_trig symbol_one grid_one hg).2.2 h).sub
    ((test_trig hn (grid_corr hn) (hg.add hl)).2.2 hs)

end PriceOfLocality.Chain
