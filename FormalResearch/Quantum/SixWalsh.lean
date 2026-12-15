import FormalResearch.Quantum.SixWalshLast

/-!
# The Walsh formula on all finite-dimensional inputs

The degree-six moments transform linearly before rescaling. No
coordinatization of eigenstates is needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p : ℝ}

theorem Side.walsh_portrait (s : Side A B p) :
    portrait (diagDual A B) (biasDual A B) = (portrait A B).walsh.dilate 2 := by
  have t : (diagDual A B)^6 = cq ((A+B)^6) ((A-B)^6) := fromBlocks_diagonal_pow _ _ _
  have g : ((diagDual A B)^6).trace.re = 2*(portrait A B).walsh.h := by
    change _ = 2*(portrait A B).cost
    rw [s.portrait_cost,t,cq_trace,trace_add,Complex.add_re]
    exact s.priceEq
  unfold portrait
  rw [g,s.walsh_U,s.walsh_V,s.walsh_W,s.walsh_X,s.walsh_Y,s.walsh_Z,s.walsh_Q]
  rfl

theorem portrait_dilate (A B : Sq ι) (c : ℝ) :
    portrait (c • A) (c • B) = (portrait A B).dilate (c^6) := by
  simp only [portrait,Spectrum.dilate,sixU,sixV,sixW,sixX,sixY,sixZ,sixQ,smul_pow,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul,Spectrum.mk.injEq]
  exact ⟨trivial,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem Side.normalized_walsh (s : Side A B p) :
    portrait (dualA A B p) (dualB A B p) = (portrait A B).walsh.dilate (1/p) := by
  have a : ∀ l : Spectrum, (l.dilate 2).dilate ((scale p)^6) = l.dilate (1/p) := by
    intro l
    rw [scale_six s.pos]
    simp only [Spectrum.dilate,Spectrum.mk.injEq]
    exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩
  rw [dualA,dualB,portrait_dilate,s.walsh_portrait,a]

end FormalResearch.Quantum.Renyi.Lower.Six
