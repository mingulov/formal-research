import FormalResearch.Quantum.SixSector
import FormalResearch.Quantum.SixCenterRemainder

/-!
# A single cone on the entire central interval

The A-coordinate support is weakened monotonically. Three raw
Walsh forms and one fixed positive combination with triple3 are
compared at the algebraic endpoint.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


set_option maxHeartbeats 2400000 in
theorem Sector.near {l : Offset} {z t : ℝ} (s : Sector l t)
    (m : Middle z) (a : z ≤ t) (b : t ≤ 3/10) : Near l (width t) z := by
  refine ⟨s.left,s.right,?_,?_,?_,?_,?_⟩
  · have g := s.a1
    simp only [cubicGram,spread] at g
    unfold sA
    linarith only [g,mul_nonneg (sub_nonneg.mpr b) s.positive.a,
      mul_nonneg (sub_nonneg.mpr a) s.positive.c,mul_nonneg (sub_nonneg.mpr a) s.positive.d]
  · have g : sD0 l (width t) z = 15/2*width z *
        cubicGram (spread l t).walsh (-2*z) 1 0 +
        (t-z)*sD0Rest t z := by
      simp only [sD0,sD0Rest,cubicGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) m.width_pos.le) (s.even _ _ _))
      (mul_nonneg (sub_nonneg.mpr a) (sD0Rest_pos m a b).le)
  · have g : sD2 l (width t) z = 15/2*width z *
        cubicGram (spread l t).walsh (-4*z) 1 2 +
        (t-z)*sD2Rest t z := by
      simp only [sD2,sD2Rest,cubicGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) m.width_pos.le) (s.even _ _ _))
      (mul_nonneg (sub_nonneg.mpr a) (sD2Rest_pos m a b).le)
  · have g : sE l (width t) z = 15*z *
        reverseGram (spread l t).walsh (-1) z (-z) +
        (t-z)*sERest t z := by
      simp only [sE,sERest,reverseGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) m.pos.le) (s.odd _ _ _))
      (mul_nonneg (sub_nonneg.mpr a) (sERest_pos m a b).le)
  · have g : sMix l (width t) z = 375*width z *
        (triple3 (spread l t).walsh + 2/25*cubicGram (spread l t).walsh (-4*z) 1 2) +
        (t-z)*sMixRest t z := by
      simp only [sMix,sMixRest,triple3,cubicGram,spread,Spectrum.walsh,width]
      ring
    rw [g]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) m.width_pos.le) (add_nonneg s.d3 (mul_nonneg (by norm_num) (s.even _ _ _))))
      (mul_nonneg (sub_nonneg.mpr a) (sMixRest_pos m a b).le)

end FormalResearch.Quantum.Renyi.Lower.Six
