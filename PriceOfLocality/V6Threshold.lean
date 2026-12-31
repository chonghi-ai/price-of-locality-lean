import PriceOfLocality.V6Convex

/-! Unique positive threshold with the sign on both sides of it. -/
noncomputable section
namespace PriceOfLocality.Five
open Real Filter Set Topology

theorem scaled_root : ∃ t : ℝ, 0 < t ∧ scaled t = 0 := by
  have hn : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ scaled x < 0 := by
    filter_upwards [self_mem_nhdsWithin,scaled_derivative.tendsto_slope_zero_right.eventually_lt_const
      (by norm_num : (-2:ℝ) < 0)] with x hx h
    simp only [zero_add,scaled_zero,sub_zero,smul_eq_mul] at h
    exact ⟨hx,neg_of_mul_neg_right h (inv_pos.mpr hx).le⟩
  obtain ⟨x,hx,hx'⟩ := hn.exists
  obtain ⟨y,hy,hy'⟩ := ((eventually_ge_atTop x).and
    (scaled_top.eventually (eventually_ge_atTop (0:ℝ)))).exists
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hy scaled_continuous.continuousOn
    (show (0:ℝ) ∈ Icc (scaled x) (scaled y) from ⟨hx'.le,hy'⟩)
  exact ⟨z,hx.trans_le hz.1,hz'⟩

def beta5 : ℝ := Classical.choose scaled_root

theorem beta5_pos : 0 < beta5 := (Classical.choose_spec scaled_root).1

theorem beta5_zero : scaled beta5 = 0 := (Classical.choose_spec scaled_root).2

theorem phi_zero : phi beta5 = 0 := by
  have he := beta5_zero
  rw [scaled_eq] at he
  exact (mul_eq_zero.mp he).resolve_left (exp_pos _).ne'

theorem phi_neg {β : ℝ} (hb : 0 < β) (hlt : β < beta5) : phi β < 0 := by
  have h := scaled_convex.secant_strict_mono (mem_univ 0) (mem_univ β) (mem_univ beta5)
    hb.ne' beta5_pos.ne' hlt
  rw [scaled_zero,beta5_zero,sub_zero,sub_zero,sub_zero,sub_zero,zero_div,div_lt_iff₀ hb,zero_mul,
    scaled_eq] at h
  exact neg_of_mul_neg_right h (exp_pos _).le

theorem phi_pos {β : ℝ} (hgt : beta5 < β) : 0 < phi β := by
  have hb := beta5_pos.trans hgt
  have h := scaled_convex.secant_strict_mono (mem_univ 0) (mem_univ beta5) (mem_univ β)
    beta5_pos.ne' hb.ne' hgt
  rw [scaled_zero,beta5_zero,sub_zero,sub_zero,sub_zero,sub_zero,zero_div,div_pos_iff_of_pos_right hb,
    scaled_eq] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

theorem phi_nonpos_iff {β : ℝ} (hb : 0 < β) : phi β ≤ 0 ↔ β ≤ beta5 := by
  constructor
  · exact fun h => le_of_not_gt (fun hgt => (phi_pos hgt).not_ge h)
  · intro h
    rcases h.lt_or_eq with hlt | rfl
    · exact (phi_neg hb hlt).le
    · exact phi_zero.le

theorem positive_root_unique : ∃! β : ℝ, 0 < β ∧ phi β = 0 := by
  refine ⟨beta5, ⟨beta5_pos,phi_zero⟩,?_⟩
  rintro β ⟨hb,he⟩
  exact le_antisymm ((phi_nonpos_iff hb).mp he.le)
    (le_of_not_gt (fun hlt => (phi_neg hb hlt).ne he))

end PriceOfLocality.Five
