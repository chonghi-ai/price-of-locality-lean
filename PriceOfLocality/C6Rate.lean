import PriceOfLocality.C6PairAction
import PriceOfLocality.C6Flux
import PriceOfLocality.C6Fourier

/-! Lemma 3.2.  No summability is used in the coefficient identity.
Twisted derivatives permit a single original jump of arbitrary parity. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Real MeasureTheory Finset Filter

variable {n : ℝ → ℝ} {L : Fam} {m : ℕ}

theorem rate_four (hn : symbol n) (hl : L ∈ locAlg (win m)) :
    S (dataK n) L = four (flux n (G m n L) (Λ m n L)) := by
  obtain ⟨hg,hd,_⟩ := chain_rates hn hl
  funext d
  obtain ⟨_,h,e⟩ := exists_large ((S_exact hn hl d).and (flux_exact hn hg hd d))
  exact h.trans e

theorem finite_pair_support {K : Cov} (hk : available K) (hl : L ∈ locAlg (win m)) (d : ℤ) :
    ∀ a : ℤ, a ∉ win m → a+d ∉ win m → omega K (D L (two a (a+d))) = 0 := by
  let v := Icc (0:ℤ) (m:ℤ)
  have hv : L ∈ locAlg v := by simpa only [v,coe_Icc] using hl
  intro a ha hb
  apply (two_support hv true d).zero hk
  rw [touching_pair]
  intro h
  rcases mem_union.mp h with h|h
  · exact ha (mem_Icc.mp h)
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [sub_add_cancel] at hb
    exact hb (mem_Icc.mp hx)

theorem chain_rate (hn : symbol n) (hl : L ∈ locAlg (win m)) :
    Trig m (G m n L) ∧ Trig m (Λ m n L) ∧ (∀ x, 0 ≤ G m n L x) ∧ (∀ x, 0 ≤ Λ m n L x) ∧
    (∀ d a : ℤ, a ∉ win m → a+d ∉ win m → omega (dataK n) (D L (two a (a+d))) = 0) ∧
    (∀ d, S (dataK n) L d = four (flux n (G m n L) (Λ m n L)) d) ∧
    (Summable (four n) → Summable (S (dataK n) L)) := by
  obtain ⟨hg,hd,hg',hd'⟩ := chain_rates hn hl
  refine ⟨hg,hd,hg',hd',finite_pair_support (symbol_available hn) hl,?_,?_⟩
  · exact congrFun (rate_four hn hl)
  · rw [rate_four hn hl]
    exact flux_summable hn hg hd

theorem four_ae {u v : ℝ → ℝ} (h : u =ᵐ[volume] v) : four u = four v := by
  funext d
  unfold four
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h] with x hx
  intro _
  rw [hx]

theorem chain_series (hn : symbol n) (hl : L ∈ locAlg (win m)) (hs : Summable (four n))
    {r : ℝ → ℝ} (hr : n =ᵐ[volume] r) (hp : Function.Periodic r (2*π)) (hc : Continuous r)
    (x : ℝ) :
    Summable (fun d : ℤ => ‖S (dataK n) L d * charW (-d) x‖) ∧
      HasSum (fun d : ℤ => S (dataK n) L d * charW (-d) x)
        (flux r (G m n L) (Λ m n L) x : ℂ) := by
  obtain ⟨hg,hd,_⟩ := chain_rates hn hl
  have h := (chain_rate hn hl).2.2.2.2.2.2 hs
  have e : S (dataK n) L = four (flux r (G m n L) (Λ m n L)) := by
    rw [rate_four hn hl]
    apply four_ae
    filter_upwards [hr] with y hy
    simp only [flux,hy]
  constructor
  · simpa only [norm_mul,char_norm,mul_one] using h.norm
  · rw [e] at h ⊢
    exact inversion (flux_per hp hg.periodic hd.periodic)
      (flux_cont hc hg.continuous hd.continuous) h x

end PriceOfLocality.Chain
