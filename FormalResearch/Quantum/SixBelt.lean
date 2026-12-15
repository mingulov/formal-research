import FormalResearch.Quantum.SixSector

/-!
# Belt sector: a rational support on [3/10, 11/20]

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


structure Belt (l : Offset) (W : ℝ) : Prop where
  g5 : 0 ≤ gap5 l W
  g6 : 0 ≤ sGap l
  a1 : 0 ≤ 189*l.a-6*l.b-27/2*l.c-9/10*l.d-15*l.e-l.f
  dg3 : 0 ≤ 31/5*W-4*l.a-4*l.b-l.c-3/5*l.d-7*l.e-l.f
  db1 : 0 ≤ 7/20*W+208/25*l.a-1088/375*l.b-64/25*l.c-32/25*l.d+88/25*l.e+264/125*l.f
  da0 : 0 ≤ 49/25*W+16*l.a+16/3*l.b-6*l.c-2/5*l.d-6*l.e-2/5*l.f
  da2 : 0 ≤ 917/50*W+80*l.a-176/75*l.b-142/5*l.c+38/25*l.d-62/5*l.e-42/25*l.f

set_option maxHeartbeats 2400000 in
theorem Sector.belt {l : Offset} {t : ℝ} (s : Sector l t)
    (a : 3/10 ≤ t) (b : t ≤ 11/20) : Belt l (width t) := by
  have i := sub_nonneg.mpr a
  have j := sub_nonneg.mpr b
  refine ⟨s.left,s.right,?_,?_,?_,?_,?_⟩
  · have g := s.a1
    simp only [cubicGram,spread] at g
    linarith only [g,mul_nonneg j s.positive.a,mul_nonneg i s.positive.c,mul_nonneg i s.positive.d]
  · have g : 31/5*width t-4*l.a-4*l.b-l.c-3/5*l.d-7*l.e-l.f =
        triple3 (spread l t).walsh +
         (336/25*(t-3/10)^0*(11/20-t)^3 +
          832/25*(t-3/10)^1*(11/20-t)^2 +
          396/25*(t-3/10)^2*(11/20-t)^1) := by
      simp only [triple3,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg s.d3 (by positivity)
  · have g : 7/20*width t+208/25*l.a-1088/375*l.b-64/25*l.c-32/25*l.d+88/25*l.e+264/125*l.f =
        reverseGram (spread l t).walsh (-1) (1/5) (-1/5) +
         (364/3125*(t-3/10)^0*(11/20-t)^3 +
          49052/3125*(t-3/10)^1*(11/20-t)^2 +
          57437/3125*(t-3/10)^2*(11/20-t)^1 +
          16749/3125*(t-3/10)^3*(11/20-t)^0) := by
      simp only [reverseGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (s.odd _ _ _) (by positivity)
  · have g : 49/25*width t+16*l.a+16/3*l.b-6*l.c-2/5*l.d-6*l.e-2/5*l.f =
        cubicGram (spread l t).walsh (-2/5) 1 0 +
         (16/3125*(t-3/10)^0*(11/20-t)^3 +
          249488/3125*(t-3/10)^1*(11/20-t)^2 +
          329628/3125*(t-3/10)^2*(11/20-t)^1 +
          62156/3125*(t-3/10)^3*(11/20-t)^0) := by
      simp only [cubicGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (s.even _ _ _) (by positivity)
  · have g : 917/50*width t+80*l.a-176/75*l.b-142/5*l.c+38/25*l.d-62/5*l.e-42/25*l.f =
        cubicGram (spread l t).walsh (-4/5) 1 2 +
         (24424/3125*(t-3/10)^0*(11/20-t)^3 +
          847432/3125*(t-3/10)^1*(11/20-t)^2 +
          825142/3125*(t-3/10)^2*(11/20-t)^1 +
          134/3125*(t-3/10)^3*(11/20-t)^0) := by
      simp only [cubicGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (s.even _ _ _) (by positivity)

set_option maxHeartbeats 3000000 in
theorem Belt.bound {l : Offset} {W : ℝ} (p : l.Positive) (w : 0 ≤ W)
    (s : Belt l W) : 0 ≤ radius l W (6/25) := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  have rg5 := mul_nonneg (show 0 ≤ 450*l.d by positivity) s.g5
  have rg6 := mul_nonneg (show 0 ≤ 11243*W+170138*l.b+252763*l.c+63432*l.d+308493*l.e+204185*l.f by positivity) s.g6
  have ra1 := mul_nonneg (show 0 ≤ 19204*W by positivity) s.a1
  have rdg3 := mul_nonneg (show 0 ≤ 954230*l.a+186221*l.b+253677*l.e+8466*l.f by positivity) s.dg3
  have rdb1 := mul_nonneg (show 0 ≤ 98869*l.b+211665*l.c+128536*l.d by positivity) s.db1
  have rda0 := mul_nonneg (show 0 ≤ 623368*l.a+167902*l.c+7347*l.d+100206*l.e+37133*l.f by positivity) s.da0
  have rda2 := mul_nonneg (show 0 ≤ 19651*l.a+64748*l.c by positivity) s.da2
  have rg5a1 := mul_nonneg s.g5 s.a1
  unfold radius energy score
  simp only [gap5,sGap] at rg5 rg6 ra1 rdg3 rdb1 rda0 rda2 rg5a1 ⊢
  linarith only [rg5,rg6,ra1,rdg3,rdb1,rda0,rda2,rg5a1,
    mul_nonneg w a,mul_nonneg w b,mul_nonneg w c,mul_nonneg w d,mul_nonneg w e,mul_nonneg w f,
    sq_nonneg l.a,mul_nonneg a b,mul_nonneg a c,mul_nonneg a d,mul_nonneg a e,mul_nonneg a f,
    sq_nonneg l.b,mul_nonneg b c,mul_nonneg b d,mul_nonneg b e,mul_nonneg b f,
    sq_nonneg l.c,mul_nonneg c d,mul_nonneg c e,mul_nonneg c f,
    sq_nonneg l.d,mul_nonneg d e,mul_nonneg d f,
    sq_nonneg l.e,mul_nonneg e f,sq_nonneg l.f]

end FormalResearch.Quantum.Renyi.Lower.Six
