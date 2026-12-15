import FormalResearch.Quantum.SevenPole

/-!
# Nine lifted coordinates and their rational bounds

On the final two coordinates, reciprocating the slope bracket swaps the endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

def liftAt (t v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | 2 => v
  | 3 => (cap t v).a
  | 4 => (cap t v).b
  | 5 => t*v
  | 6 => v*(cap t v).a
  | 7 => 1/ratio t v
  | 8 => t/ratio t v
  | _ => 0

def liftedEdge (t x : ℝ) (j : Tile) : ℕ → ℝ
  | 1 => t
  | 2 => knot x j
  | 3 => (edgeTip t x j).a
  | 4 => (edgeTip t x j).b
  | 5 => t*knot x j
  | 6 => knot x j*(edgeTip t x j).a
  | 7 => 1/ratio t (knot x j)
  | 8 => t/ratio t (knot x j)
  | _ => 0

variable {t x v : ℝ} {j : Tile} {i : ℕ}

theorem ratio_pos (p : 0 ≤ t) (q : 0 ≤ v) : 0 < ratio t v :=
  div_pos (mul_pos (by norm_num) (fac_pos p)) (mul_pos (h_pos p) (fac_pos q))

theorem ChartRange.edge_den (a : ChartRange t x) (q : j = -1 ∨ j = 1)
    (lo : 1 ≤ i) (hi : i ≤ 8) : 0 < val x 0 (upperDen j i) := by
  have b := a.cap_pos q
  have d := a.den_pos
  have g := a.gpos
  have r := a.r_top_pos
  interval_cases i <;> simp only [upperDen,val_mul] <;> positivity

theorem ChartRange.edge_eq (a : ChartRange t x) (q : j = -1 ∨ j = 1)
    (lo : 1 ≤ i) (hi : i ≤ 8) :
    val x 0 (upperNum j i) = liftedEdge t x j i * val x 0 (upperDen j i) := by
  have r := ratio_pos a.pos (a.knot_nn q).1
  have e : val x 0 colX = t*val x 0 denX := a.eq
  interval_cases i <;> simp only [upperNum,upperDen,liftedEdge,val_mul,a.A_num q,a.B_num q,
    a.knot_eq,e,a.r_rev q]
  all_goals field_simp

def shade (x : ℝ) (i : ℕ) := val x 0 (chartX i)

theorem ChartRange.raw_error (a : ChartRange t x) (q : j = -1 ∨ j = 1)
    (lo : 1 ≤ i) (hi : i ≤ 8) :
    0 ≤ x*shade x 0 + val x 0 j*500000000*(1+x)^2*
      (shade x i-shade x 0*liftedEdge t x j i) := by
  have c := error_test i lo hi
  have b : certified (scaleX^16 * errorExpr j i) := by
    rcases q with rfl|rfl; exact c.1; exact c.2
  have h := certified.nonneg b a.axis
  rw [val_mul,val_pow,a.scale] at h
  have f := nonneg_of_mul_nonneg_right h (pow_pos (by linarith [a.axis] : 0 < 1+x) _)
  simp only [errorExpr,val_add,val_mul,val_sub,val_pow,val_X,a.scale,a.edge_eq q lo hi] at f
  rw [val_num] at f
  norm_num at f
  apply nonneg_of_mul_nonneg_left _ (a.edge_den q lo hi)
  unfold shade
  linarith only [f]


end FormalResearch.Quantum.Renyi.Lower.Seven
