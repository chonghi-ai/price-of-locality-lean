import PriceOfLocality.P6Gap
import PriceOfLocality.Circle

noncomputable section
namespace PriceOfLocality.RingCAR
open Finset
variable {N : ℕ}

open Real Filter Topology

def gridMin (f : ℝ → ℝ) (n : ℕ) := univ.inf' univ_nonempty (fun i : Fin (n+1) => f (angle i))
def gridMax (f : ℝ → ℝ) (n : ℕ) := univ.sup' univ_nonempty (fun i : Fin (n+1) => f (angle i))

theorem hit_grid (x : ℝ) (hx : x ∈ Set.Ico 0 (2*π)) :
    ∃ j : (n : ℕ) → Fin (n+1), Tendsto (fun n => angle (j n)) atTop (𝓝 x) := by
  let y (n : ℕ) := x * (↑(n+1 : ℕ):ℝ) / (2*π)
  have hm (n : ℕ) : ⌊y n⌋₊ < n+1 := by
    rw [Nat.floor_lt (by unfold y; have := hx.1; positivity)]
    unfold y
    rw [div_lt_iff₀ two_pi_pos,mul_comm]
    exact mul_lt_mul_of_pos_left hx.2 (by positivity)
  refine ⟨fun n => ⟨_, hm n⟩,?_⟩
  have ht : Tendsto (fun n : ℕ => 2*π / (↑(n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show
    Tendsto (fun n : ℕ => x - 2*π / (↑(n+1:ℕ):ℝ)) atTop (𝓝 x) from
    by simpa using (tendsto_const_nhds (x := x)).sub ht) tendsto_const_nhds
  · intro n
    have hh := (div_lt_iff₀ two_pi_pos).mp (show x * (↑(n+1:ℕ):ℝ) / (2*π) <
        (⌊y n⌋₊:ℝ)+1 from Nat.lt_floor_add_one _)
    change x - _ ≤ 2*π*↑⌊y n⌋₊ / (↑(n+1 : ℕ):ℝ)
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith
  · intro n
    change 2*π*↑⌊y n⌋₊ / (↑(n+1 : ℕ):ℝ) ≤ x
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (le_div_iff₀ two_pi_pos).mp (Nat.floor_le (show 0 ≤ y n by
      unfold y; have := hx.1; positivity))

theorem grid_test {f : ℝ → ℝ} {m : ℕ} (h : Trig m f) {a : ℝ} (ha : a ∈ Set.range f) :
    ∃ j : (n : ℕ) → Fin (n+1), Tendsto (fun n => f (angle (j n))) atTop (𝓝 a) := by
  rw [← h.periodic.image_Icc two_pi_pos 0,zero_add] at ha
  obtain ⟨x,hx,rfl⟩ := ha
  by_cases he : x = 2*π
  · have hh := h.periodic 0
    rw [zero_add] at hh
    exact ⟨fun _ => 0,by simp [angle,he,hh]⟩
  obtain ⟨j,hj⟩ := hit_grid x ⟨hx.1,lt_of_le_of_ne hx.2 he⟩
  exact ⟨j,(h.continuous.tendsto x).comp hj⟩

theorem grid_extrema {f : ℝ → ℝ} {m : ℕ} (h : Trig m f) {a b : ℝ}
    (ha : IsLeast (Set.range f) a) (hb : IsGreatest (Set.range f) b) :
    Tendsto (gridMin f) atTop (𝓝 a) ∧ Tendsto (gridMax f) atTop (𝓝 b) := by
  obtain ⟨j,hj⟩ := grid_test h ha.1
  obtain ⟨k,hk⟩ := grid_test h hb.1
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hj
    (fun _ => le_inf' _ _ fun i _ => ha.2 ⟨angle i,rfl⟩)
    (fun n => inf'_le _ (mem_univ (j n))),
    tendsto_of_tendsto_of_tendsto_of_le_of_le hk tendsto_const_nhds
    (fun n => le_sup' (fun i : Fin (n+1) => f (angle i)) (mem_univ (k n)))
    (fun _ => sup'_le _ _ fun i _ => hb.2 ⟨angle i,rfl⟩)⟩

theorem grid_gap {l g : ℝ → ℝ} {m : ℕ} (hl : Trig m l) (hg : Trig m g)
    (hp : ∀ x, 0 < l x + g x) :
    Tendsto (fun n => gridMin (fun x => g x + l x) n / gridMax (fun x => g x + l x) n)
      atTop (𝓝 (circGap g l)) := by
  have h := hg.add hl
  have hc : IsCompact (circRange g l) := by
    rw [circRange,← h.periodic.image_Icc two_pi_pos 0]
    exact isCompact_Icc.image h.continuous
  have hn : (circRange g l).Nonempty := Set.range_nonempty _
  have ha := hc.isLeast_sInf hn
  have hb := hc.isGreatest_sSup hn
  obtain ⟨h1,h2⟩ := grid_extrema h ha hb
  apply h1.div h2
  exact (lt_of_lt_of_le (by change 0 < g 0 + l 0; rw [add_comm]; exact hp 0) (hb.2 ⟨0,rfl⟩)).ne'

end PriceOfLocality.RingCAR
