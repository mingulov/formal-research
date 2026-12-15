import FormalResearch.Quantum.SixOffset

/-!
# A seven-row quadratic certificate for the direct square

The coefficientwise remainder has nonnegative coefficients in
W,a,b,c,d,e,f. This proof is real polynomial arithmetic; a search
for multipliers is not a trusted step.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


structure Offset.Rows (l : Offset) (W : ℝ) : Prop where
  a0 : 0 ≤ 120*l.a-2*l.b-30*l.c-6*l.d+6*l.f
  a1 : 0 ≤ 360*l.a-6*l.b-45*l.c-3*l.d-15*l.e-l.f
  b1 : 0 ≤ -75*l.a+64*l.b+15*l.c+33*l.d-75*l.e-21*l.f
  g5 : 0 ≤ 120*W-240*l.a+8*l.b-45*l.c-3*l.d+45*l.e+3*l.f
  g6 : 0 ≤ l.c-l.d+l.e-l.f
  d4 : 0 ≤ 30*W-180*l.a+68*l.b-15*l.c-9*l.d-75*l.e+3*l.f
  d8 : 0 ≤ 120*W+120*l.a-128*l.b+15*l.c-15*l.d-255*l.e-33*l.f

set_option maxHeartbeats 2300000 in
theorem Offset.Rows.ball {l : Offset} {W : ℝ} (p : l.Positive) (w : 0 ≤ W) (s : l.Rows W) :
    energy l + loss l ≤ W*(30*l.a+l.b) := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  have x₀ := mul_nonneg (show 0 ≤ 7092*W+186*l.a+1438*l.b+8738*l.c+206*l.f by positivity) s.a0
  have x₁ := mul_nonneg (show 0 ≤ 1144*W by positivity) s.a1
  have y₁ := mul_nonneg (show 0 ≤ 341*W+3354*l.e+278*l.f by positivity) s.b1
  have g₅ := mul_nonneg (show 0 ≤ 13291*l.a+1222*l.c by positivity) s.g5
  have g₆ := mul_nonneg (show 0 ≤ 35251*W+66399*l.c+16135*l.d+1813*l.e+18893*l.f by positivity) s.g6
  have d₄ := mul_nonneg (show 0 ≤ 1188*l.c by positivity) s.d4
  have d₈ := mul_nonneg
    (show 0 ≤ 1388*l.a+819*l.b+338*l.c+491*l.d+54*l.e by positivity) s.d8
  unfold energy score loss
  linarith only [x₀,x₁,y₁,g₅,g₆,d₄,d₈,
    mul_nonneg w a,mul_nonneg w b,mul_nonneg w c,mul_nonneg w d,mul_nonneg w e,mul_nonneg w f,
    sq_nonneg l.a,mul_nonneg a b,mul_nonneg a c,mul_nonneg a d,mul_nonneg a e,mul_nonneg a f,
    sq_nonneg l.b,mul_nonneg b c,mul_nonneg b d,mul_nonneg b e,mul_nonneg b f,
    sq_nonneg l.c,mul_nonneg c d,mul_nonneg c e,mul_nonneg c f,
    sq_nonneg l.d,mul_nonneg d e,mul_nonneg d f,
    sq_nonneg l.e,mul_nonneg e f,sq_nonneg l.f]

end FormalResearch.Quantum.Renyi.Lower.Six
