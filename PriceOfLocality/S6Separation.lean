import PriceOfLocality.S6Iterate

/-! Positive-root separation on a general compact interval, the full
input needed in (5.10). -/
noncomputable section
namespace PriceOfLocality.Ell
open Real Set Lower

theorem scaled_ratio (H : Multiset ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    realRatio (H.map (fun x => x/b)) t = realRatio H (b*t) := by
  rw [realRatio,realRatio,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro x _
  have h : (x/b-t)/(x/b+t) = (x-b*t)/(x+b*t) := by
    rw [div_sub' hb.ne', div_add' _ _ _ hb.ne',div_div_div_cancel_right₀ hb.ne']
    ring
  exact congrArg (fun y : ℝ => y^2) h

theorem positive_separation : Lower.separation mu := by
  intro H a b v hH _ ha hab hv hv' he
  have hb := ha.trans hab
  have hr : a/b ∈ Ioo (0:ℝ) 1 := ⟨div_pos ha hb,(div_lt_one hb).mpr hab⟩
  let H' := H.map (fun x => x/b)
  have hh : ∀ z ∈ H', 0 < z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact div_pos (hH x hx) hb
  have ht : ∀ t ∈ Icc (a/b) 1, realRatio H' t ≤ v := by
    intro t ht
    rw [scaled_ratio H hb]
    exact he _ ⟨(div_le_iff₀' hb).mp ht.1,mul_le_of_le_one_right hb.le ht.2⟩
  have hs := separation_unit hr ⟨hv,hv'⟩ hh ht
  rw [div_le_iff₀ (sq_pos_of_pos pi_pos),mul_comm (mu v)]
  simpa only [H',Multiset.card_map] using hs

end PriceOfLocality.Ell
