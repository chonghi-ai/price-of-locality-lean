import PriceOfLocality.C6Family

/-! The translation-invariant Wick state on local polynomials. For any arrays
whose two-point data converge, all fixed local moments have the indicated limit. -/
noncomputable section
namespace PriceOfLocality.Chain
open RingCAR Finset Filter Topology Fin.CommRing

abbrev ArrayN := ∀ l : ℕ, Fin (l+1) → ℝ

def represent (X : Fam) (f : Cov → ℂ) : Prop :=
  finiteDep f ∧ ∀ (l : ℕ) (n : Fin (l+1) → ℝ) (t : ℤ), ev (density n) (X t l) = f (ringCov n)

theorem existence {X : Fam} (hx : X ∈ localAlg) : ∃ f, represent X f := by
  refine local_induction (p := fun Y => ∃ f, represent Y f) ?_ ?_ ?_ hx
  · intro w
    exact ⟨_,dep_wick w.length w, fun _ n t => wick_finite n t w.length w le_rfl⟩
  · rintro A B ⟨f,hf,h⟩ ⟨g,hg,u⟩
    refine ⟨_,dep_add hf hg,?_⟩
    intro l n t
    change ev (density n) (A t l + B t l) = f _ + g _
    rw [ev_add,h,u]
  · rintro z A ⟨f,hf,h⟩
    refine ⟨_,dep_mul (dep_const z) hf,?_⟩
    intro l n t
    change ev (density n) (z • A t l) = z * f _
    rw [ev_smul,h]

def moment (X : Fam) : Cov → ℂ := Classical.epsilon (represent X)

theorem moment_rep {X : Fam} (hx : X ∈ localAlg) : represent X (moment X) :=
  Classical.epsilon_spec (existence hx)

def omega (K : Cov) (X : Fam) : ℂ := moment X K

def samples (K : Cov) (p : ArrayN) : Prop :=
  Tendsto (fun l => ringCov (p l)) atTop (𝓝 K)

def available (K : Cov) : Prop := ∃ p, samples K p

variable {K : Cov} {p : ArrayN} {X Y : Fam}

theorem local_limit (hp : samples K p) (hx : X ∈ localAlg) (t : ℤ) :
    Tendsto (fun l => ev (density (p l)) (X t l)) atTop (𝓝 (omega K X)) := by
  simp only [(moment_rep hx).2]
  exact ((moment_rep hx).1.1.tendsto K).comp hp

theorem local_unique (h : available K) (hx : X ∈ localAlg) (f : Cov → ℂ)
    (hc : Continuous f)
    (hf : ∀ (l : ℕ) (n : Fin (l+1) → ℝ), ev (density n) (X 0 l) = f (ringCov n)) :
    omega K X = f K := by
  obtain ⟨p,hp⟩ := h
  apply tendsto_nhds_unique (local_limit hp hx 0)
  simp only [hf]
  exact (hc.tendsto K).comp hp

theorem mon_mem (w : List Atom) : mon w ∈ localAlg := by
  induction w with
  | nil => exact localAlg.one_mem
  | cons b s hs => exact localAlg.mul_mem (gen_mem (Set.mem_univ _)) hs

theorem omega_wick (h : available K) (w : List Atom) :
    omega K (mon w) = wick K w.length w :=
  local_unique h (mon_mem w) _ (dep_wick w.length w).1
    (fun _ n => wick_finite n 0 w.length w le_rfl)

theorem omega_cov (h : available K) (a b : ℤ) :
    omega K (star (c a) * c b) = K.1 (b-a) := by
  refine local_unique h (localAlg.mul_mem (loc_star (c_mem _)) (c_mem _))
    (fun U => U.1 (b-a)) ((continuous_apply _).comp continuous_fst) ?_
  intro l n
  change ev (density n) (star (site ann ((a+0:ℤ):Fin (l+1))) *
    site ann ((b+0:ℤ):Fin (l+1))) = fMom n (b-a)
  rw [add_zero,add_zero,mom_site]

theorem omega_one (h : available K) : omega K 1 = 1 := by
  simpa only [mon_nil,List.length_nil,wick] using omega_wick h []

theorem omega_add (h : available K) (hx : X ∈ localAlg) (hy : Y ∈ localAlg) :
    omega K (X+Y) = omega K X + omega K Y := by
  obtain ⟨p,hp⟩ := h
  apply tendsto_nhds_unique (local_limit hp (localAlg.add_mem hx hy) 0)
  simp only [Pi.add_apply,ev_add]
  exact (local_limit hp hx 0).add (local_limit hp hy 0)

theorem omega_smul (h : available K) (hx : X ∈ localAlg) (z : ℂ) :
    omega K (z • X) = z * omega K X := by
  obtain ⟨p,hp⟩ := h
  apply tendsto_nhds_unique (local_limit hp (localAlg.smul_mem hx z) 0)
  simp only [Pi.smul_apply,ev_smul]
  exact (local_limit hp hx 0).const_mul z

theorem omega_tau (h : available K) (hx : X ∈ localAlg) (s : ℤ) :
    omega K (tau s X) = omega K X := by
  obtain ⟨p,hp⟩ := h
  exact tendsto_nhds_unique (local_limit hp (loc_tau s hx) 0) (local_limit hp hx (s+0))

theorem omega_same (h : available K) (hx : X ∈ localAlg) (hy : Y ∈ localAlg)
    (he : Same X Y) : omega K X = omega K Y := by
  obtain ⟨p,hp⟩ := h
  apply tendsto_nhds_unique (local_limit hp hx 0)
  refine (local_limit hp hy 0).congr' ?_
  filter_upwards [he] with l hl
  exact congrArg _ (hl 0).symm

theorem omega_positive (hp : samples K p) (hn : ∀ l i, p l i ∈ Set.Icc (0:ℝ) 1)
    (hx : X ∈ localAlg) :
    0 ≤ (omega K (star X*X)).re ∧ ((omega K (star X*X)).re : ℂ) = omega K (star X*X) := by
  have H := local_limit hp (localAlg.mul_mem (loc_star hx) hx) 0
  have U := (Complex.continuous_re.tendsto _).comp H
  constructor
  · exact ge_of_tendsto U (Eventually.of_forall fun l => square_nonneg (hn l) _)
  apply tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp U)
  refine H.congr' (Eventually.of_forall fun l => ?_)
  exact ev_square _ _

end PriceOfLocality.Chain
