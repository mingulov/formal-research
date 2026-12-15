import FormalResearch.Quantum.SixBracket

/-!
# Exact formulas for the lifted coordinates

The two auxiliary roots enclose the true complementary bias.\nThis controls all components of the cap in one direction or the other.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def dualRise (t v : ℝ) := v/(1-t)
def alphaCap (t f : ℝ) := (5*h t*f-t^2-10*t-5)/(5*t)
def betaCap (t f : ℝ) := (1-t)^2*(1-h t*f^3)/t
def rhoCap (t f : ℝ) := 2*alphaCap t f-betaCap t f/15+14/5+2*t/5

variable {t v x i j : ℝ}

theorem dualRise_eq (e : t < 1) (v : ℝ) : v = (1-t)*dualRise t v :=
  (mul_div_cancel₀ _ (sub_pos.mpr e).ne').symm

theorem Pair.dualRise_curve (a : Pair t v) (e : t < 1) : curveEq t (dualRise t v) = 0 := by
  apply mul_left_cancel₀ (sub_pos.mpr e).ne'
  have f := a.eq
  nth_rw 1 [dualRise_eq e v] at f
  simp only [curveEq,h] at f ⊢
  linarith only [f]

theorem curve_increasing (p : 0 < t) (q : t < 1) (a : 0 ≤ i) (b : i < j) :
    curveEq t i < curveEq t j := by
  have g : 0 < 1-t := sub_pos.mpr q
  have l := mul_lt_mul_of_pos_left b (h_pos p.le)
  unfold curveEq
  apply sub_lt_sub_right
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos l
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left b.le (by positivity)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b.le 2) (by positivity)))
    (mul_nonneg (h_pos p.le).le a) (by have := a.trans_lt b; positivity)

theorem ChartRange.bracket (a : ChartRange t x) (q : Pair t v) :
    knot x (-1) ≤ dualRise t v ∧ dualRise t v ≤ knot x 1 := by
  have i : 0 ≤ dualRise t v := div_nonneg q.y0 (sub_pos.mpr a.hi).le
  have j := a.curve_bracket
  have e := q.dualRise_curve a.hi
  constructor
  · by_contra! h
    linarith only [j.1,e,curve_increasing a.pos a.hi i h]
  · by_contra! h
    linarith only [j.2,e,curve_increasing a.pos a.hi (a.knot_pos gNumerators.2).le h]

theorem Pair.ratio_dualRise (a : Pair t v) (e : t < 1) :
    t*ratio t v = h t*dualRise t v*(1-(1-t)*dualRise t v) := by
  have h := a.ratio_eq
  unfold width at h
  have f : v*(1-v) = (1-t)*dualRise t v*(1-(1-t)*dualRise t v) := by
    rw [← dualRise_eq e v]
  rw [f] at h
  apply mul_left_cancel₀ (sub_pos.mpr e).ne'
  linarith only [h]

theorem Pair.alpha (a : Pair t v) (p : 0 < t) (e : t < 1) :
    (cap t v).a = alphaCap t (dualRise t v) := by
  have f := a.dualRise_curve e
  have r := a.ratio_dualRise e
  have d := congrArg (fun z => z*v) r
  conv_rhs at d => arg 2; rw [dualRise_eq e v]
  unfold curveEq at f
  simp only [cap,tip,alphaCap]
  rw [eq_div_iff (by positivity)]
  linarith only [f,r,d]

theorem Pair.beta (a : Pair t v) (p : 0 < t) (e : t < 1) :
    (cap t v).b = betaCap t (dualRise t v) := by
  have f := a.dualRise_curve e
  have r := a.ratio_dualRise e
  have d := congrArg (fun z => z*v) r
  conv_rhs at d => arg 2; rw [dualRise_eq e v]
  unfold curveEq at f
  simp only [cap,tip,betaCap]
  rw [eq_div_iff p.ne']
  linarith only [f,r,d]

theorem Pair.rho (a : Pair t v) (p : 0 < t) (e : t < 1) :
    ratio t v = rhoCap t (dualRise t v) := by
  rw [rhoCap,← a.alpha p e,← a.beta p e]
  simp only [cap,tip]
  ring


end FormalResearch.Quantum.Renyi.Lower.Six
