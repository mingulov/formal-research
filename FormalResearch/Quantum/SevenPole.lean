import FormalResearch.Quantum.SevenBracket

/-!
# Exact rational formulas at the bracket endpoints

The denominator varies in the opposite direction from the slope.
Only the chosen interval endpoints are needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

variable {t x v : ℝ} {j : Tile}

theorem knot_neg_neg (x : ℝ) (j : Tile) : knot x (- -j) = knot x j := by
  simp only [knot,gNum,val_add,val_mul,val_neg,neg_neg]

theorem ChartRange.knot_nn (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    0 ≤ knot x j ∧ 0 ≤ knot x (-j) := by
  rcases q with rfl|rfl
  · rw [knot_neg_neg]
    exact ⟨a.knot_pos gNumerators.1,a.knot_pos gNumerators.2⟩
  · exact ⟨a.knot_pos gNumerators.2,a.knot_pos gNumerators.1⟩

theorem ChartRange.r_den (a : ChartRange t x) (j : Tile) :
    val x 0 (ratioDen j) =
      h t*fac (knot x (-j)) * val x 0 denX^4 * val x 0 gDen^4 := by
  rw [ratioDen,val_mul,val_mul,a.price,factor_num (a.knot_eq _)]
  ring

theorem ChartRange.r_pos (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    0 < val x 0 (ratioDen j) := by
  rw [a.r_den]
  exact mul_pos (mul_pos (mul_pos (h_pos a.pos) (fac_pos (a.knot_nn q).2))
    (pow_pos a.den_pos _)) (pow_pos a.gpos _)

theorem ChartRange.r_top (a : ChartRange t x) :
    val x 0 ratioNum = 64*fac t * val x 0 denX^4 * val x 0 gDen^4 := by
  rw [ratioNum,val_mul,val_mul,val_num,
    factor_num (show val x 0 colX = t*val x 0 denX from a.eq),val_pow]
  norm_num only [Nat.cast_ofNat]
  ring

theorem ChartRange.r_top_pos (a : ChartRange t x) : 0 < val x 0 ratioNum := by
  rw [a.r_top]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (fac_pos a.pos))
    (pow_pos a.den_pos _)) (pow_pos a.gpos _)

theorem ChartRange.r_num (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    val x 0 ratioNum = ratio t (knot x (-j))*val x 0 (ratioDen j) := by
  have g := h_pos a.pos
  have f := fac_pos (a.knot_nn q).2
  rw [a.r_top,a.r_den,ratio]
  field_simp

theorem ChartRange.r_rev (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    val x 0 ratioNum = ratio t (knot x j)*val x 0 (ratioDen (-j)) := by
  have g := h_pos a.pos
  have f := fac_pos (a.knot_nn q).1
  rw [a.r_top,a.r_den,knot_neg_neg,ratio]
  field_simp

theorem ChartRange.cap_pos (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    0 < val x 0 (capBase j) := by
  rw [capBase,val_mul,val_mul,val_mul,val_num]
  exact mul_pos (mul_pos (mul_pos (by norm_num) a.gpos) (a.r_pos q)) a.den_pos

def edgeTip (t x : ℝ) (j : Tile) := tip t (knot x j) (ratio t (knot x (-j)))

theorem ChartRange.A_num (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    val x 0 (capANum j) = (edgeTip t x j).a*val x 0 (capBase j) := by
  simp only [capANum,capBase,val_sub,val_add,val_mul,show val x 0 colX = t*val x 0 denX from a.eq,a.knot_eq,a.r_num q,edgeTip,tip]
  repeat rw [val_num]
  norm_num only [Nat.cast_ofNat]
  ring

theorem ChartRange.B_num (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    val x 0 (capBNum j) = (edgeTip t x j).b*val x 0 (capBase j) := by
  simp only [capBNum,capBase,val_sub,val_add,val_mul,show val x 0 colX = t*val x 0 denX from a.eq,a.knot_eq,a.r_num q,edgeTip,tip]
  repeat rw [val_num]
  norm_num only [Nat.cast_ofNat]
  ring


end FormalResearch.Quantum.Renyi.Lower.Seven
