import FormalResearch.Quantum.SeventhWords

/-!
# Real and imaginary parts under XOR at order seven

The chiral pair contributes 2(Re₁ Re₂ − Im₁ Im₂), not just an
ordinary product of two real coordinates.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

theorem reverse_pair (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A*A*B*B*B*A*B).trace = star (A*A*B*A*B*B*B).trace := by
  rw [← trace_conjTranspose]
  simp only [conjTranspose_mul,ha.eq,hb.eq,← Matrix.mul_assoc,rotate_bbbabaa]

theorem reverse_re (ha : A.IsHermitian) (hb : B.IsHermitian) :
    sR A B = sE A B := by
  rw [sR,sE,reverse_pair ha hb]
  rfl

theorem seven_real (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A*A*A*A*A*B*B).trace = (sA A B:ℂ) ∧
    (A*A*A*A*B*A*B).trace = (sB A B:ℂ) ∧
    (A*A*A*B*A*A*B).trace = (sC A B:ℂ) ∧
    (A*A*A*B*B*B*B).trace = (sD A B:ℂ) ∧
    (A*A*B*B*A*B*B).trace = (sF A B:ℂ) ∧
    (A*B*A*B*A*B*B).trace = (sG A B:ℂ) ∧
    (A*B*B*B*B*B*B).trace = (sH A B:ℂ) := by
  have real (Z : Sq ι) (h : Zᴴ.trace = Z.trace) : Z.trace = (Z.trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((trace_conjTranspose Z).symm.trans h)).symm
  refine ⟨real _ ?_,real _ ?_,real _ ?_,real _ ?_,real _ ?_,real _ ?_,real _ ?_⟩ <;>
    simp only [conjTranspose_mul,ha.eq,hb.eq,← Matrix.mul_assoc,
      rotate_bbaaaaa,rotate_babaaaa,rotate_baabaaa,rotate_bbbbaaa,rotate_bbabbaa,rotate_bbababa,rotate_bbbbbba]

theorem seven_tensor (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    seven (A ⊗ₖ N) (B ⊗ₖ E) =
      sA A B*sA N E + sB A B*sB N E + sC A B*sC N E + sD A B*sD N E +
      2*(sE A B*sE N E - sI A B*sI N E) +
      sF A B*sF N E + sG A B*sG N E + sH A B*sH N E := by
  obtain ⟨a,b,c,d,f,g,h⟩ := seven_real ha hb
  simp only [seven,sA,sB,sC,sD,sE,sF,sG,sH,← mul_kronecker_mul,trace_kronecker]
  rw [a,b,c,d,f,g,h]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    sA,sB,sC,sD,sF,sG,sH,sI]

end

end FormalResearch.Quantum.Renyi
