import FormalResearch.Quantum.LowerFiveTangent

/-!
# A product estimate for two intersecting linear constraints

Average the two affine slopes before multiplying the support
bounds. Only four weighted inequalities and a nonnegative product
of the two unused margins are needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {a b x y z t L T : ℝ}

structure RatioPair (a b : ℝ) : Prop where
  al : dualGap ≤ a
  ah : a ≤ 1
  bl : dualGap ≤ b
  bh : b ≤ 1
  prod : a*b = dualGap

theorem Pair.ratios (s : Pair x y) : RatioPair (ratio x y) (ratio y x) :=
  ⟨s.range.1,s.range.2,s.flip.range.1,s.flip.range.2,s.product⟩

theorem RatioPair.flip (p : RatioPair a b) : RatioPair b a :=
  ⟨p.bl,p.bh,p.al,p.ah,(mul_comm _ _).trans p.prod⟩

theorem RatioPair.pos (p : RatioPair a b) : 0 < a :=
  lt_of_lt_of_le (by norm_num [dualGap]) p.al

theorem RatioPair.line_eq (p : RatioPair a b) : (1+a)/2 = a*slope b := by
  have t := p.prod
  unfold dualGap at t
  unfold slope
  linarith

structure Poly (a b x y L : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  first : (1+a)/2*x + y ≤ L
  second : x + (1+b)/2*y ≤ L

theorem Poly.cut (p : RatioPair a b) (s : Poly a b x y L) :
    Poly a b x y (min L (x+y)) := by
  refine ⟨s.xn,s.yn,le_min s.first ?_,le_min s.second ?_⟩
  · linarith [mul_le_mul_of_nonneg_right p.ah s.xn]
  · linarith [mul_le_mul_of_nonneg_right p.bh s.yn]

theorem Poly.nn (p : RatioPair a b) (s : Poly a b x y L) : 0 ≤ L := by
  have k := p.pos
  exact le_trans (add_nonneg (mul_nonneg (by positivity) s.xn) s.yn) s.first

theorem Poly.product (p : RatioPair a b) (s : Poly a b x y L) (r : Poly b a z t T) :
    x*z + y*t + a*x*t + b*y*z ≤ L*T := by
  have u := s.cut p
  have v := r.cut p.flip
  refine le_trans ?_ (mul_le_mul (min_le_left L (x+y)) (min_le_left T (z+t))
    (v.nn p.flip) (s.nn p))
  have g := mul_nonneg (sub_nonneg.mpr (min_le_right L (x+y)))
    (sub_nonneg.mpr (min_le_right T (z+t)))
  linarith [mul_le_mul_of_nonneg_right u.first v.yn,mul_le_mul_of_nonneg_right u.second v.xn,
    mul_le_mul_of_nonneg_right v.first u.yn,mul_le_mul_of_nonneg_right v.second u.xn]

end FormalResearch.Quantum.Renyi.Lower.Five
