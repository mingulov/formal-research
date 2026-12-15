import FormalResearch.Quantum.PackedChart

/-!
# A rational bracket for the complementary bias

The division by 1−t is valid only on the open side t<1.\nThe endpoint is already handled by Joint.one.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def chartAt (t : ℝ) := (1-t)/(t-6/25)

structure ChartRange (t x : ℝ) : Prop where
  pos : 0 < t
  hi : t < 1
  axis : 0 ≤ x
  eq : val x 0 tX = t*val x 0 denX

variable {t x v : ℝ}

theorem chart_range (a : midpoint < t) (b : t < 1) : ChartRange t (chartAt t) := by
  have g : 0 < t-6/25 := by linarith [middle.lo]
  refine ⟨by linarith,b,div_nonneg (by linarith) g.le,?_⟩
  simp only [tX,denX,scaleX,val_X,val_add,val_mul]
  repeat rw [val_num]
  norm_num
  have e : chartAt t*(t-6/25)=1-t := div_mul_cancel₀ _ g.ne'
  linarith only [e]

theorem ChartRange.scale (_a : ChartRange t x) : val x 0 scaleX = 1+x := by
  simp only [scaleX,val_X,val_add]
  repeat rw [val_num]
  norm_num

theorem ChartRange.den_pos (a : ChartRange t x) : 0 < val x 0 denX := by
  simp only [denX,val_mul,a.scale]
  repeat rw [val_num]
  norm_num
  linarith [a.axis]

theorem ChartRange.d (a : ChartRange t x) : val x 0 dX = (1-t)*val x 0 denX := by
  have f := a.eq
  simp only [dX,tX,denX,val_X,val_add,val_mul,a.scale] at f ⊢
  repeat rw [val_num] at f
  repeat rw [val_num]
  norm_num at f ⊢
  linarith

theorem ChartRange.price (a : ChartRange t x) : val x 0 hX = h t*(val x 0 denX)^3 := by
  simp only [hX,h,val_add,val_mul,val_pow,a.eq]
  repeat rw [val_num]
  norm_num
  ring

theorem ChartRange.gpos (a : ChartRange t x) : 0 < val x 0 gDen := by
  have f := a.axis
  have d := a.den_pos
  simp only [gDen,jDen,val_X,val_add,val_mul,val_pow]
  repeat rw [val_num]
  norm_num
  positivity

theorem ChartRange.cap_pos (a : ChartRange t x) : 0 < val x 0 capBase := by
  have d := a.den_pos
  have g := a.gpos
  have e := a.pos
  simp only [capBase,smallBase,val_mul,val_pow,a.eq]
  repeat rw [val_num]
  norm_num
  positivity

def knot (x : ℝ) (j : Tile) := val x 0 (gNum j)/val x 0 gDen

theorem ChartRange.knot_eq (a : ChartRange t x) (j : Tile) :
    val x 0 (gNum j) = knot x j * val x 0 gDen :=
  (div_mul_cancel₀ _ a.gpos.ne').symm

def curveEq (t f : ℝ) :=
  h t*f*(15+15*(1-t)*f+(1-t)^2*f^2) - (31+16*t+t^2)

theorem ChartRange.curve (a : ChartRange t x) (j : Tile) :
    val x 0 (eqNum j) = curveEq t (knot x j) * val x 0 denX^5 * val x 0 gDen^3 := by
  simp only [eqNum,curveEq,val_add,val_mul,val_sub,val_pow,a.knot_eq,a.price,a.eq,a.d]
  repeat rw [val_num]
  norm_num
  ring

theorem ChartRange.knot_pos (a : ChartRange t x) {j : Tile} (f : certified (gNum j-1)) :
    0 < knot x j := by
  have e := certified.nonneg f a.axis
  simp only [val_sub] at e
  repeat rw [val_num] at e
  norm_num at e
  exact div_pos (by linarith) a.gpos

theorem ChartRange.curve_bracket (a : ChartRange t x) :
    curveEq t (knot x (-1)) ≤ 0 ∧ 0 ≤ curveEq t (knot x 1) := by
  have e := certified.nonneg equation_test.1 a.axis
  have f := certified.nonneg equation_test.2 a.axis
  rw [val_neg,a.curve,neg_nonneg] at e
  rw [a.curve] at f
  have d := pow_pos a.den_pos 5
  have g := pow_pos a.gpos 3
  exact ⟨nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left e g) d,
    nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left f g) d⟩


end FormalResearch.Quantum.Renyi.Lower.Six
