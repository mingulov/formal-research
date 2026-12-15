import FormalResearch.Quantum.SevenLift

/-!
# Ordered endpoints for every lifted coordinate

The true A-coordinate is nonnegative. The lower approximation to it
need not be: use the true factor when increasing the multiplier v.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

variable {t x v l m u w V W : ℝ}

theorem ratio_order (p : 0 ≤ t) (a : 0 ≤ l) (b : l ≤ m) :
    ratio t m ≤ ratio t l := by
  apply div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (fac_pos p).le)
    (mul_pos (h_pos p) (fac_pos a))
  apply mul_le_mul_of_nonneg_left _ (h_pos p).le
  have := a.trans b
  unfold fac
  gcongr

theorem tip_order (a : 0 ≤ l) (b : l ≤ m) (c : 0 ≤ u) (d : u ≤ w) :
    (tip t l u).a ≤ (tip t m w).a ∧ (tip t l u).b ≤ (tip t m w).b := by
  have := c.trans d
  simp only [tip]
  constructor <;> gcongr

theorem ChartRange.lift_order (a : ChartRange t x) (q : Pair t v) {i : ℕ}
    (lo : 1 ≤ i) (hi : i ≤ 8) :
    liftedEdge t x (-1) i ≤ liftAt t v i ∧ liftAt t v i ≤ liftedEdge t x 1 i := by
  have p := a.pos
  have b := a.bracket q
  have n := a.knot_pos gNumerators.1
  have m := a.knot_pos gNumerators.2
  have r := ratio_order p n b.1
  have g := ratio_order p q.y0 b.2
  have z := q.ratio_pos
  have w := ratio_pos p m
  have d := tip_order (t := t) n b.1 w.le g
  have e := tip_order (t := t) q.y0 b.2 z.le r
  interval_cases i <;> simp only [liftedEdge,liftAt,edgeTip,knot_neg_neg]
  · exact ⟨le_rfl,le_rfl⟩
  · exact b
  · exact ⟨d.1,e.1⟩
  · exact ⟨d.2,e.2⟩
  · exact ⟨mul_le_mul_of_nonneg_left b.1 p,mul_le_mul_of_nonneg_left b.2 p⟩
  · exact ⟨(mul_le_mul_of_nonneg_left d.1 n).trans (mul_le_mul_of_nonneg_right b.1 q.cap_pos),
      mul_le_mul b.2 e.1 q.cap_pos m⟩
  · exact ⟨div_le_div_of_nonneg_left zero_le_one z r,div_le_div_of_nonneg_left zero_le_one w g⟩
  · exact ⟨div_le_div_of_nonneg_left p z r,div_le_div_of_nonneg_left p w g⟩

theorem shade_pos (a : 0 ≤ x) : 0 < shade x 0 := by
  have e := certified.nonneg denominator_test.2 a
  rw [val_sub,val_num] at e
  norm_num at e
  unfold shade
  linarith only [e]

set_option maxHeartbeats 800000 in
theorem shade_both {i : ℕ} (a : i ≤ 8) :
    certified (6499999999*chartX 0-500000000*chartX i) ∧
    certified (6499999999*chartX 0+500000000*chartX i) := by
  interval_cases i <;> decide +kernel

theorem shade_size (a : 0 ≤ x) {i : ℕ} (b : i ≤ 8) :
    500000000*|shade x i| ≤ 6499999999*shade x 0 := by
  have h := certified.nonneg (shade_both b).1 a
  have g := certified.nonneg (shade_both b).2 a
  simp only [val_sub,val_add,val_mul] at h g
  repeat rw [val_num] at h
  repeat rw [val_num] at g
  norm_num at h g
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 500000000),← abs_mul,abs_le]
  unfold shade
  constructor <;> linarith


end FormalResearch.Quantum.Renyi.Lower.Seven
