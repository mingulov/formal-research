import FormalResearch.Quantum.SixKnot

/-!
# Scaled evaluations of cap coordinates

A common positive denominator controls both cap coordinates.\nThe reciprocal has its own strictly positive denominator.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def extra0 (t v w A B : ℝ) :=
  ((60*v+30)*A-2*B-w*(240+48*t)+24*(1-t))/100

def extra1 (t v w A B : ℝ) :=
  ((180*v+90)*A-6*B-w*(360+24*t)-8*(1-t))/100

variable {t x v : ℝ}

theorem ChartRange.A_num (a : ChartRange t x) (j : Tile) :
    val x 0 (capANum j) = alphaCap t (knot x j) * val x 0 capBase := by
  have g := a.pos
  simp only [capANum,capBase,smallBase,val_add,val_mul,val_sub,val_pow,a.knot_eq,a.price,a.eq]
  repeat rw [val_num]
  norm_num [alphaCap]
  field_simp
  ring

theorem ChartRange.B_num (a : ChartRange t x) (j : Tile) :
    val x 0 (capBNum j) = betaCap t (knot x j) * val x 0 capBase := by
  have g := a.pos
  simp only [capBNum,capBase,smallBase,val_mul,val_sub,val_pow,a.knot_eq,a.price,a.eq,a.d]
  repeat rw [val_num]
  norm_num [betaCap]
  field_simp

theorem ChartRange.r_num (a : ChartRange t x) (j : Tile) :
    val x 0 (ratioNum j) = rhoCap t (knot x j) * (15*val x 0 capBase) := by
  simp only [ratioNum,val_add,val_mul,val_sub,a.A_num,a.B_num,a.eq]
  repeat rw [val_num]
  norm_num [rhoCap,capBase,val_mul]
  ring

theorem ChartRange.extra_zero (a : ChartRange t x) (j : Tile) :
    val x 0 (extraZero j) =
      extra0 t ((1-t)*knot x j) ((1-t)*knot x (-j))
        (alphaCap t (knot x j)) (betaCap t (knot x j)) * val x 0 extraDen := by
  simp only [extraZero,extraDen,val_mul,val_add,val_sub,val_pow,a.A_num,a.B_num,
    a.knot_eq,a.eq,a.d]
  repeat rw [val_num]
  norm_num [extra0]
  ring

theorem ChartRange.extra_one (a : ChartRange t x) (j : Tile) :
    val x 0 (extraOne j) =
      extra1 t ((1-t)*knot x j) ((1-t)*knot x (-j))
        (alphaCap t (knot x j)) (betaCap t (knot x j)) * val x 0 extraDen := by
  simp only [extraOne,extraDen,val_mul,val_add,val_sub,val_pow,a.A_num,a.B_num,
    a.knot_eq,a.eq,a.d]
  repeat rw [val_num]
  norm_num [extra1]
  ring

theorem ChartRange.extra_pos (a : ChartRange t x) : 0 < val x 0 extraDen := by
  have b := a.cap_pos
  have c := a.den_pos
  have d := a.gpos
  simp only [extraDen,val_mul,val_pow]
  repeat rw [val_num]
  norm_num
  positivity

theorem ChartRange.apos (a : ChartRange t x) {j : Tile} (f : j = -1 ∨ j = 1) :
    0 ≤ alphaCap t (knot x j) := by
  have g : certified (capANum j) := by rcases f with rfl|rfl; exact A_test.1; exact A_test.2
  have h := certified.nonneg g a.axis
  rw [a.A_num] at h
  exact nonneg_of_mul_nonneg_left h a.cap_pos

theorem ChartRange.rpos (a : ChartRange t x) {j : Tile} (f : j = -1 ∨ j = 1) :
    0 < rhoCap t (knot x j) := by
  have g : certified (ratioNum j-1) := by rcases f with rfl|rfl; exact ratio_test.1; exact ratio_test.2
  have h := certified.nonneg g a.axis
  rw [val_sub,val_num,a.r_num] at h
  have d := a.cap_pos
  norm_num at h
  exact pos_of_mul_pos_left (by linarith : 0 < rhoCap t (knot x j)*(15*val x 0 capBase))
    (by positivity)


end FormalResearch.Quantum.Renyi.Lower.Six
