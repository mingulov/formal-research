import FormalResearch.Quantum.SixSector

/-!
# Far sector: a rational support on [11/20, 1]

The reflected polynomials are bounded by exhibiting their
remainders in a positive Bernstein basis. The quadratic
certificate uses only the listed nonnegative rows.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


structure Far (l : Offset) (W : ℝ) : Prop where
  g5 : 0 ≤ gap5 l W
  g6 : 0 ≤ sGap l
  a1 : 0 ≤ 270*l.a-6*l.b-99/4*l.c-33/20*l.d-15*l.e-l.f
  dg8 : 0 ≤ 8*W+8*l.a-128/15*l.b+l.c-l.d-17*l.e-11/5*l.f
  db2 : 0 ≤ 59/10*W+96*l.a-96/5*l.b-48*l.c-144/5*l.d+48*l.e+144/5*l.f
  da8 : 0 ≤ 4901/50*W+192*l.a+512/15*l.b-166*l.c+158/5*l.d-102*l.e+94/5*l.f

set_option maxHeartbeats 2400000 in
theorem Sector.far {l : Offset} {t : ℝ} (s : Sector l t)
    (a : 11/20 ≤ t) (b : t ≤ 1) : Far l (width t) := by
  have i := sub_nonneg.mpr a
  have j := sub_nonneg.mpr b
  refine ⟨s.left,s.right,?_,?_,?_,?_⟩
  · have g := s.a1
    simp only [cubicGram,spread] at g
    linarith only [g,mul_nonneg j s.positive.a,mul_nonneg i s.positive.c,mul_nonneg i s.positive.d]
  · have g : 8*width t+8*l.a-128/15*l.b+l.c-l.d-17*l.e-11/5*l.f =
        ((spread l t).walsh.u-4*(spread l t).walsh.v+3*(spread l t).walsh.w) +
         (88/9*(t-11/20)^0*(1-t)^3 +
          160/9*(t-11/20)^1*(1-t)^2) := by
      simp only [spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg s.d8 (by positivity)
  · have g : 59/10*width t+96*l.a-96/5*l.b-48*l.c-144/5*l.d+48*l.e+144/5*l.f =
        reverseGram (spread l t).walsh (-4) 0 0 +
         (2/81*(t-11/20)^0*(1-t)^3 +
          3658/81*(t-11/20)^1*(1-t)^2 +
          2360/81*(t-11/20)^2*(1-t)^1) := by
      simp only [reverseGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (s.odd _ _ _) (by positivity)
  · have g : 4901/50*width t+192*l.a+512/15*l.b-166*l.c+158/5*l.d-102*l.e+94/5*l.f =
        cubicGram (spread l t).walsh 0 1 8 +
         (2/405*(t-11/20)^0*(1-t)^3 +
          181462/405*(t-11/20)^1*(1-t)^2 +
          39208/81*(t-11/20)^2*(1-t)^1) := by
      simp only [cubicGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (s.even _ _ _) (by positivity)

set_option maxHeartbeats 3000000 in
theorem Far.bound {l : Offset} {W : ℝ} (p : l.Positive) (w : 0 ≤ W)
    (s : Far l W) : 0 ≤ radius l W (6/25) := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  have rg5 := mul_nonneg (show 0 ≤ 112518*l.a+6951*l.d by positivity) s.g5
  have rg6 := mul_nonneg (show 0 ≤ 98378*W+10541890*l.c+1070188*l.d+1899976*l.e+1812815*l.f by positivity) s.g6
  have ra1 := mul_nonneg (show 0 ≤ 224959*W by positivity) s.a1
  have rdg8 := mul_nonneg (show 0 ≤ 2381799*l.a+1037024*l.b+1617128*l.e+215617*l.f by positivity) s.dg8
  have rdb2 := mul_nonneg (show 0 ≤ 132346*l.b+129524*l.c+44080*l.d by positivity) s.db2
  have rda8 := mul_nonneg (show 0 ≤ 110882*l.a+12331*l.b+215960*l.c by positivity) s.da8
  have rg5g6 := mul_nonneg s.g5 s.g6
  have rg5a1 := mul_nonneg s.g5 s.a1
  have ra1dg8 := mul_nonneg s.a1 s.dg8
  unfold radius energy score
  simp only [gap5,sGap] at rg5 rg6 ra1 rdg8 rdb2 rda8 rg5g6 rg5a1 ra1dg8 ⊢
  linarith only [rg5,rg6,ra1,rdg8,rdb2,rda8,rg5g6,rg5a1,ra1dg8,
    mul_nonneg w a,mul_nonneg w b,mul_nonneg w c,mul_nonneg w d,mul_nonneg w e,mul_nonneg w f,
    sq_nonneg l.a,mul_nonneg a b,mul_nonneg a c,mul_nonneg a d,mul_nonneg a e,mul_nonneg a f,
    sq_nonneg l.b,mul_nonneg b c,mul_nonneg b d,mul_nonneg b e,mul_nonneg b f,
    sq_nonneg l.c,mul_nonneg c d,mul_nonneg c e,mul_nonneg c f,
    sq_nonneg l.d,mul_nonneg d e,mul_nonneg d f,
    sq_nonneg l.e,mul_nonneg e f,sq_nonneg l.f]

end FormalResearch.Quantum.Renyi.Lower.Six
