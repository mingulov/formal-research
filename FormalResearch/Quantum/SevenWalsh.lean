import FormalResearch.Quantum.SevenWalshTwo
import FormalResearch.Quantum.SevenWalshFour
import FormalResearch.Quantum.SevenWalshTail

/-!
# The Walsh formula on all finite-dimensional inputs

The degree-seven moments transform linearly before rescaling. No
coordinatization of eigenstates is needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open Six (diagDual biasDual)
variable {p : ℝ}

theorem Side.walsh_portrait (s : Side A B p) :
    portrait (diagDual A B) (biasDual A B) = (portrait A B).walsh.dilate 2 := by
  have t : (diagDual A B)^7 = cq ((A+B)^7) ((A-B)^7) := fromBlocks_diagonal_pow _ _ _
  have g : ((diagDual A B)^7).trace.re = 2*(portrait A B).walsh.h := by
    change _ = 2*(portrait A B).cost
    rw [s.portrait_cost,t,cq_trace,trace_add,Complex.add_re]
    exact s.priceEq
  unfold portrait
  rw [g,s.walsh_A,s.walsh_B,s.walsh_C,s.walsh_D,s.walsh_E,s.walsh_F,s.walsh_G,s.walsh_H,s.walsh_I]
  rfl

theorem portrait_dilate (A B : Sq ι) (c : ℝ) :
    portrait (c • A) (c • B) = (portrait A B).dilate (c^7) := by
  simp only [portrait,Spectrum.dilate,sA,sB,sC,sD,sE,sF,sG,sH,sI,smul_pow,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,Complex.smul_im,smul_eq_mul,Spectrum.mk.injEq]
  exact ⟨trivial,by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem Side.normalized_walsh (s : Side A B p) :
    portrait (dualA A B p) (dualB A B p) = (portrait A B).walsh.dilate (1/p) := by
  have a : ∀ l : Spectrum, (l.dilate 2).dilate ((scale p)^7) = l.dilate (1/p) := by
    intro l
    rw [scale_seven s.pos]
    simp only [Spectrum.dilate,Spectrum.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩
  rw [dualA,dualB,portrait_dilate,s.walsh_portrait,a]

end FormalResearch.Quantum.Renyi.Lower.Seven
