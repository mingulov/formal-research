import FormalResearch.Quantum.SixBall

/-!
# The seven supports follow from the two cubic tests

For t ≥ 1/2, clear the factor t before comparing each homogeneous
row. The last two estimates are read in the reflected picture.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem row_a0 {l : Offset} {t : ℝ} (p : l.Positive) (a : 1/2 ≤ t) (b : t ≤ 1)
    (u : 0 ≤ cubicGram (spread l t) (-2*t) 1 0) :
    0 ≤ 120*l.a-2*l.b-30*l.c-6*l.d+6*l.f := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < t by linarith)
  simp only [cubicGram,spread] at u
  linarith only [u,mul_nonneg (sub_nonneg.mpr a) p.a,mul_nonneg (sub_nonneg.mpr b) p.b,
    mul_nonneg (sub_nonneg.mpr a) p.f]

theorem row_a1 {l : Offset} {t : ℝ} (p : l.Positive) (a : 1/2 ≤ t) (b : t ≤ 1)
    (u : 0 ≤ cubicGram (spread l t) (-3*t) 1 1) :
    0 ≤ 360*l.a-6*l.b-45*l.c-3*l.d-15*l.e-l.f := by
  apply nonneg_of_mul_nonneg_right _ (show 0 < t by linarith)
  simp only [cubicGram,spread] at u
  linarith only [u,mul_nonneg (sub_nonneg.mpr a) p.a,mul_nonneg (sub_nonneg.mpr b) p.b,
    mul_nonneg (sub_nonneg.mpr b) p.e,mul_nonneg (sub_nonneg.mpr b) p.f]

theorem row_b1 {l : Offset} {t : ℝ} (p : l.Positive) (a : 1/2 ≤ t) (b : t ≤ 1)
    (u : 0 ≤ reverseGram (spread l t) (-1) t (-t)) :
    0 ≤ -75*l.a+64*l.b+15*l.c+33*l.d-75*l.e-21*l.f := by
  have n : 0 < t := by linarith
  apply nonneg_of_mul_nonneg_right _ n
  simp only [reverseGram,spread] at u
  linarith only [u,mul_nonneg n.le (mul_nonneg (sub_nonneg.mpr a) p.a),
    mul_nonneg (sub_nonneg.mpr a) p.b,mul_nonneg n.le (mul_nonneg (sub_nonneg.mpr b) p.c),
    mul_nonneg n.le (mul_nonneg (sub_nonneg.mpr b) p.d)]

theorem row_d4 {l : Offset} {t : ℝ} (a : 1/2 ≤ t) (b : t ≤ 1)
    (u : 0 ≤ (spread l t).walsh.x-2*(spread l t).walsh.y+(spread l t).walsh.z) :
    0 ≤ 30*width t-180*l.a+68*l.b-15*l.c-9*l.d-75*l.e+3*l.f := by
  have n : 0 ≤ t := by linarith
  simp only [Spectrum.walsh,spread] at u
  unfold width
  linarith only [u,mul_nonneg (mul_nonneg n (sub_nonneg.mpr b)) (sub_nonneg.mpr a)]

theorem row_d8 {l : Offset} {t : ℝ} (a : 1/2 ≤ t)
    (u : 0 ≤ (spread l t).walsh.u-4*(spread l t).walsh.v+3*(spread l t).walsh.w) :
    0 ≤ 120*width t+120*l.a-128*l.b+15*l.c-15*l.d-255*l.e-33*l.f := by
  have n : 0 ≤ t := by linarith
  simp only [Spectrum.walsh,spread] at u
  unfold width
  linarith only [u,mul_nonneg n (sq_nonneg (1-t))]

end FormalResearch.Quantum.Renyi.Lower.Six
