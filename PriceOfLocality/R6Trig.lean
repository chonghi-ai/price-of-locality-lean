import PriceOfLocality.FTrig

noncomputable section
namespace PriceOfLocality.RingCAR
open Real
variable {m n : ℕ} {f g : ℝ → ℝ}

theorem trig_translate (h : Trig m f) (u : ℝ) : Trig m (fun x => f (u+x)) := by
  induction h with
  | cos k hk =>
    simpa only [mul_add,cos_add,sub_eq_add_neg,neg_mul] using
      ((Trig.cos k hk).scale (cos (k*u))).add ((Trig.sin k hk).scale (-sin (k*u)))
  | sin k hk =>
    simpa only [mul_add,sin_add] using
      ((Trig.cos k hk).scale (sin (k*u))).add ((Trig.sin k hk).scale (cos (k*u)))
  | add _ _ hi hj => exact hi.add hj
  | scale _ a hi => exact hi.scale a

theorem trig_subwave {a b : ℕ} (ha : a ≤ m) (hb : b ≤ n) :
    Trig (m+n) (fun x : ℝ => cos (a*x-b*x)) ∧ Trig (m+n) (fun x : ℝ => sin (a*x-b*x)) := by
  rcases le_total b a with h|h
  · simpa only [Nat.cast_sub h, sub_mul] using
      And.intro (Trig.cos (a-b) (show a-b ≤ m+n by omega)) (Trig.sin (a-b) (by omega : a-b ≤ m+n))
  · have eq (x : ℝ) : a*x-b*x = -(((b-a:ℕ):ℝ)*x) := by rw [Nat.cast_sub h]; ring
    simp only [eq, cos_neg,sin_neg]
    exact ⟨Trig.cos _ (by omega), by simpa only [neg_one_mul] using
      (Trig.sin (b-a) (by omega : b-a ≤ m+n)).scale (-1)⟩

theorem trig_prod (hf : Trig m f) (hg : Trig n g) : Trig (m+n) (fun x => f x*g x) := by
  induction hf with
  | add _ _ hi hj => simpa only [add_mul] using hi.add hj
  | scale _ a hi => simpa only [mul_assoc] using hi.scale a
  | cos k hk =>
    induction hg with
    | add _ _ hi hj => simpa only [mul_add] using hi.add hj
    | scale _ a hi => simpa only [mul_left_comm a] using hi.scale a
    | cos l hl =>
      convert (((Trig.cos (k+l) (Nat.add_le_add hk hl)).add (trig_subwave hk hl).1).scale (1/2)) using 1
      funext x
      rw [Nat.cast_add,add_mul,cos_add,cos_sub]; ring
    | sin l hl =>
      convert (((Trig.sin (k+l) (Nat.add_le_add hk hl)).add
        ((trig_subwave hk hl).2.scale (-1))).scale (1/2)) using 1
      funext x
      rw [Nat.cast_add,add_mul,sin_add,sin_sub]; ring
  | sin k hk =>
    induction hg with
    | add _ _ hi hj => simpa only [mul_add] using hi.add hj
    | scale _ a hi => simpa only [mul_left_comm a] using hi.scale a
    | cos l hl =>
      convert (((Trig.sin (k+l) (Nat.add_le_add hk hl)).add (trig_subwave hk hl).2).scale (1/2)) using 1
      funext x
      rw [Nat.cast_add,add_mul,sin_add,sin_sub]; ring
    | sin l hl =>
      convert (((trig_subwave hk hl).1.add
        ((Trig.cos (k+l) (Nat.add_le_add hk hl)).scale (-1))).scale (1/2)) using 1
      funext x
      rw [Nat.cast_add,add_mul,cos_add,cos_sub]; ring

theorem trig_pair (hf : Trig m f) (c : ℝ) :
    ∃ p : Polynomial ℝ, ∀ x, p.eval (cos x) = f (c+x) * f (c-x) := by
  have h := trig_translate hf c
  obtain ⟨p,_,hp⟩ := (trig_prod h (trig_reflect h)).evenPart
  exact ⟨p,fun x => by rw [hp,neg_neg,sub_eq_add_neg]; ring⟩

end PriceOfLocality.RingCAR
