import FormalResearch.Quantum.LowerTangent

/-!
# A dual pair of polygons

Normalize the two coordinates separately. A positive functional
on the first polygon is bounded by the three nonzero vertices.
The dual polygon has the supporting slopes exchanged. Only the
intersection–intersection case requires a polynomial identity.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def line (a b : ℝ) := (44+38*a-9*b)/80

structure RatioPair (a b : ℝ) : Prop where
  al : dualGap ≤ a
  ah : a ≤ 1
  bl : dualGap ≤ b
  bh : b ≤ 1
  prod : a*b = dualGap

variable {a b x y z t A' B' L T : ℝ}

theorem Pair.ratios (s : Pair x y) : RatioPair (ratio x y) (ratio y x) :=
  ⟨s.range.1,s.range.2,s.flip.range.1,s.flip.range.2,s.product⟩

theorem RatioPair.flip (p : RatioPair a b) : RatioPair b a :=
  ⟨p.bl,p.bh,p.al,p.ah,(mul_comm _ _).trans p.prod⟩

theorem RatioPair.pos (p : RatioPair a b) : 0 < a :=
  lt_of_lt_of_le (by norm_num [dualGap]) p.al

theorem RatioPair.line_eq (p : RatioPair a b) : line a b = a*slope b := by
  have e := p.prod
  unfold dualGap at e
  unfold line slope shape
  linarith [congrArg (fun z : ℝ => z*b) e]

theorem RatioPair.line_low (p : RatioPair a b) : a ≤ line a b := by
  rw [p.line_eq]
  have s : 1 ≤ slope b := by
    have e := p.bl
    unfold dualGap at e
    simpa [shape,slope] using
      shape_incr (a := 0) (b := 9*b/2-1) (by linarith) (by linarith [p.bh])
  exact le_mul_of_one_le_right p.pos.le s

theorem RatioPair.line_high (p : RatioPair a b) : line a b ≤ 1 := by
  have e := p.bl
  unfold dualGap at e
  unfold line
  linarith [p.ah]

theorem RatioPair.corner (p : RatioPair a b) :
    let U := 1-line b a
    let V := 1-line a b
    2*U*V + a*U^2 + b*V^2 ≤ (1-line a b*line b a)^2 := by
  have r : 9*a*b-2 = 0 := by
    have e := p.prod
    unfold dualGap at e
    linarith
  have sum : a+b ≤ 11/9 := by
    linarith [mul_nonneg (sub_nonneg.mpr p.ah) (sub_nonneg.mpr p.bh)]
  let Q := 29241*(a^2+b^2) - 276318*(a+b) + 437917
  have q : 0 ≤ Q := by unfold Q; linarith [sq_nonneg a,sq_nonneg b]
  have id : (1-line a b*line b a)^2 -
      (2*(1-line b a)*(1-line a b)+a*(1-line b a)^2+b*(1-line a b)^2) =
      (1-a)^2*(1-b)^2*Q/10240000 := by
    unfold Q line
    linear_combination
      -(12996*a^3*b-25992*a^3-148800*a^2*b+416388*a^2+12996*a*b^3-148800*a*b^2+
        427459*a*b-857360*a-25992*b^3+416388*b^2-857360*b+793414)/40960000 * r
  dsimp only
  rw [← sub_nonneg,id]
  positivity

structure Poly (a b x y L : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  first : line a b*x + y ≤ L
  second : x + line b a*y ≤ L

theorem Poly.support (p : RatioPair a b) (s : Poly a b x y L)
    {r q : ℝ} (tn : 0 ≤ T) (r0 : r ≤ T) (q0 : q ≤ T)
    (mid : (1-line b a)*r + (1-line a b)*q ≤ (1-line a b*line b a)*T) :
    r*x + q*y ≤ L*T := by
  rcases p.line_high.eq_or_lt with z|z
  · have e := s.first
    rw [z,one_mul] at e
    linarith [mul_le_mul_of_nonneg_right e tn,mul_le_mul_of_nonneg_right r0 s.xn,
      mul_le_mul_of_nonneg_right q0 s.yn]
  rcases p.flip.line_high.eq_or_lt with w|w
  · have e := s.second
    rw [w,one_mul] at e
    linarith [mul_le_mul_of_nonneg_right e tn,mul_le_mul_of_nonneg_right r0 s.xn,
      mul_le_mul_of_nonneg_right q0 s.yn]
  rcases le_total ((1-line a b)*x) ((1-line b a)*y) with u|u
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr w)
    linarith [mul_le_mul_of_nonneg_right mid s.xn,
      mul_le_mul_of_nonneg_right q0 (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.first tn) (sub_pos.mpr w).le]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr z)
    linarith [mul_le_mul_of_nonneg_right mid s.yn,
      mul_le_mul_of_nonneg_right r0 (sub_nonneg.mpr u),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.second tn) (sub_pos.mpr z).le]

theorem Poly.product (p : RatioPair a b) (s : Poly a b x y L) (r : Poly b a z t T) :
    x*z + y*t + a*x*t + b*y*z ≤ L*T := by
  have r0 : z+a*t ≤ T :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right p.line_low r.yn) _) r.second
  have q0 : b*z+t ≤ T :=
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_right p.flip.line_low r.xn) _) r.first
  have ht : 0 ≤ T := le_trans (add_nonneg r.xn (mul_nonneg p.pos.le r.yn)) r0
  have hp := p.line_high
  have hq := p.flip.line_high
  have pos : 0 ≤ 1-line a b*line b a := by
    exact sub_nonneg.mpr ((mul_le_mul hp hq (p.flip.pos.le.trans p.flip.line_low)
      zero_le_one).trans (by norm_num))
  have mid : (1-line b a)*(z+a*t)+(1-line a b)*(b*z+t) ≤ (1-line a b*line b a)*T := by
    have u : (1-line b a)+(1-line a b)*b ≤ 1-line a b*line b a := by
      linarith [mul_le_mul_of_nonneg_left p.flip.line_low (sub_nonneg.mpr hp)]
    have v : (1-line b a)*a+(1-line a b) ≤ 1-line a b*line b a := by
      linarith [mul_le_mul_of_nonneg_left p.line_low (sub_nonneg.mpr hq)]
    have corner := p.corner
    dsimp only at corner
    have e := Poly.support p.flip r pos u v (by linarith)
    linarith
  linarith [Poly.support p s ht r0 q0 mid]

end FormalResearch.Quantum.Renyi.Lower
