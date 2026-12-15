import FormalResearch.Quantum.SixPole

/-!
# Nine separated coordinates and their rational bounds

The denominator used for the last two coordinates is bounded via\nthe *opposite* slope enclosure, since reciprocation reverses order.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def liftAt (t v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | 2 => v
  | 3 => (cap t v).a
  | 4 => (cap t v).b
  | 5 => extra0 t v v (cap t v).a (cap t v).b
  | 6 => extra1 t v v (cap t v).a (cap t v).b
  | 7 => 1/ratio t v
  | 8 => t/ratio t v
  | _ => 0

def liftedEdge (t x : ℝ) (j : Tile) : ℕ → ℝ
  | 1 => t
  | 2 => (1-t)*knot x j
  | 3 => alphaCap t (knot x j)
  | 4 => betaCap t (knot x (-j))
  | 5 => extra0 t ((1-t)*knot x j) ((1-t)*knot x (-j))
      (alphaCap t (knot x j)) (betaCap t (knot x j))
  | 6 => extra1 t ((1-t)*knot x j) ((1-t)*knot x (-j))
      (alphaCap t (knot x j)) (betaCap t (knot x j))
  | 7 => 1/rhoCap t (knot x (-j))
  | 8 => t/rhoCap t (knot x (-j))
  | _ => 0

theorem knot_neg_neg (x : ℝ) (j : Tile) : knot x (- -j) = knot x j := by
  simp only [knot,gNum,val_add,val_mul,val_neg,neg_neg]

variable {t x v : ℝ} {j : Tile} {i : ℕ}

theorem ChartRange.r_rev (a : ChartRange t x) (q : j = -1 ∨ j = 1) :
    0 < rhoCap t (knot x (-j)) := by
  rcases q with rfl|rfl
  · rw [knot_neg_neg]
    exact a.rpos (Or.inr rfl)
  · exact a.rpos (Or.inl rfl)

theorem ChartRange.edge_den (a : ChartRange t x) (q : j = -1 ∨ j = 1)
    (lo : 1 ≤ i) (hi : i ≤ 8) : 0 < val x 0 (upperDen j i) := by
  have b := a.cap_pos
  have d := a.den_pos
  have g := a.gpos
  have f := a.extra_pos
  have r := a.r_rev q
  interval_cases i <;> simp only [upperDen,val_mul,a.r_num] <;> positivity

theorem ChartRange.edge_eq (a : ChartRange t x) (q : j = -1 ∨ j = 1)
    (lo : 1 ≤ i) (hi : i ≤ 8) :
    val x 0 (upperNum j i) = liftedEdge t x j i * val x 0 (upperDen j i) := by
  have r := a.r_rev q
  interval_cases i <;> simp only [upperNum,upperDen,liftedEdge,val_mul,a.A_num,a.B_num,
    a.knot_eq,a.d,a.eq,a.extra_zero,a.extra_one,a.r_num]
  · ring
  all_goals rw [val_num]; norm_num; field_simp

def shade (x : ℝ) (i : ℕ) := val x 0 (chartX i)

theorem ChartRange.raw_error (a : ChartRange t x) (q : j = -1 ∨ j = 1)
    (lo : 1 ≤ i) (hi : i ≤ 8) :
    0 ≤ x*shade x 0 + val x 0 j*1500000*(1+x)*
      (shade x i-shade x 0*liftedEdge t x j i) := by
  have c := error_test i lo hi
  have b : certified (scaleX^20 * errorExpr j i) := by
    rcases q with rfl|rfl; exact c.1; exact c.2
  have h := certified.nonneg b a.axis
  rw [val_mul,val_pow,a.scale] at h
  have f := nonneg_of_mul_nonneg_right h (pow_pos (by linarith [a.axis] : 0 < 1+x) _)
  simp only [errorExpr,val_add,val_mul,val_sub,val_X,a.scale,a.edge_eq q lo hi] at f
  rw [val_num] at f
  norm_num at f
  apply nonneg_of_mul_nonneg_left _ (a.edge_den q lo hi)
  unfold shade
  linarith only [f]


end FormalResearch.Quantum.Renyi.Lower.Six
