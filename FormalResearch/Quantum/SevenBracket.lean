import FormalResearch.Quantum.SevenChart

/-!
# The implicit root is inside a degree-ten rational bracket

No order-seven dual parameter is computed numerically in the proof.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

def chartAt (t : ℝ) := 4*t/(1-t)

structure ChartRange (t x : ℝ) : Prop where
  pos : 0 ≤ t
  hi : t < 1
  axis : 0 ≤ x
  eq : x = t * val x 0 denX

variable {t x v : ℝ}

theorem chart_range (a : 0 ≤ t) (b : t < 1) : ChartRange t (chartAt t) := by
  have g : 0 < 1-t := sub_pos.mpr b
  refine ⟨a,b,div_nonneg (by positivity) g.le,?_⟩
  have e : chartAt t*(1-t) = 4*t := div_mul_cancel₀ _ g.ne'
  rw [denX,val_add,val_num,val_X]
  norm_num
  linarith only [e]

theorem ChartRange.scale (_a : ChartRange t x) : val x 0 scaleX = 1+x := by
  rw [scaleX,val_add,val_num,val_X]
  norm_num

theorem ChartRange.den_pos (a : ChartRange t x) : 0 < val x 0 denX := by
  rw [denX,val_add,val_num,val_X]
  have := a.axis
  positivity

theorem ChartRange.gpos (a : ChartRange t x) : 0 < val x 0 gDen := by
  have e := certified.nonneg denominator_test.1 a.axis
  rw [val_sub,val_num] at e
  norm_num at e
  linarith only [e]

def knot (x : ℝ) (j : Tile) := val x 0 (gNum j)/val x 0 gDen

theorem ChartRange.knot_eq (a : ChartRange t x) (j : Tile) :
    val x 0 (gNum j) = knot x j * val x 0 gDen :=
  (div_mul_cancel₀ _ a.gpos.ne').symm

theorem price_num {u w : Tile} {z : ℝ} (f : val x 0 u = z*val x 0 w) :
    val x 0 (priceNum u w) = h z*(val x 0 w)^3 := by
  simp only [priceNum,h,val_add,val_mul,val_pow,f]
  repeat rw [val_num]
  norm_num
  ring

theorem factor_num {u w : Tile} {z : ℝ} (f : val x 0 u = z*val x 0 w) :
    val x 0 (factorNum u w) = fac z*(val x 0 w)^4 := by
  simp only [factorNum,fac,val_add,val_mul,val_pow,f]
  repeat rw [val_num]
  norm_num
  ring

theorem ChartRange.price (a : ChartRange t x) : val x 0 hX = h t*(val x 0 denX)^3 :=
  price_num a.eq

theorem ChartRange.curve (a : ChartRange t x) (j : Tile) :
    val x 0 (eqNum j) =
      (h t*h (knot x j)-64) * val x 0 denX^3 * val x 0 gDen^3 := by
  rw [eqNum,val_sub,val_mul,a.price,price_num (a.knot_eq j)]
  simp only [val_mul,val_pow]
  rw [val_num]
  norm_num
  ring

theorem ChartRange.knot_pos (a : ChartRange t x) {j : Tile} (f : certified (gNum j)) :
    0 ≤ knot x j := div_nonneg (certified.nonneg f a.axis) a.gpos.le

theorem ChartRange.bracket (a : ChartRange t x) (q : Pair t v) :
    knot x (-1) ≤ v ∧ v ≤ knot x 1 := by
  have e := certified.nonneg equation_test.1 a.axis
  have f := certified.nonneg equation_test.2 a.axis
  rw [val_neg,a.curve,neg_nonneg] at e
  rw [a.curve] at f
  have d := pow_pos a.den_pos 3
  have g := pow_pos a.gpos 3
  have u := nonpos_of_mul_nonpos_left (nonpos_of_mul_nonpos_left e g) d
  have w := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left f g) d
  exact ⟨(h_compare (a.knot_pos gNumerators.1) q.y0).mp
    (le_of_mul_le_mul_left (by linarith only [u,q.eq]) (h_pos a.pos)),
    (h_compare q.y0 (a.knot_pos gNumerators.2)).mp
    (le_of_mul_le_mul_left (by linarith only [w,q.eq]) (h_pos a.pos))⟩


end FormalResearch.Quantum.Renyi.Lower.Seven
