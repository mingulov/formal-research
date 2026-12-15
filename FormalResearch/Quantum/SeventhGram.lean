import FormalResearch.Quantum.SeventhTensor

/-!
# A real Gram cone at order seven

Seven nonnegative coordinates control the real part of the tensor
covariance. The fifth and seventh mix even and odd B counts, so use
the two weights A±B instead of just A.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι]

def r₁ (A B : Sq ι) := sA A B - 2*sB A B + sC A B
def r₂ (A B : Sq ι) := sB A B - sC A B
def r₃ (A B : Sq ι) := sD A B - 2*sE A B + sG A B
def r₄ (A B : Sq ι) := sD A B - sF A B
def r₅ (A B : Sq ι) := sB A B - 2*sD A B + sF A B
def r₆ (A B : Sq ι) := sF A B - sG A B
def r₇ (A B : Sq ι) := sG A B - sH A B
def chiral (A B : Sq ι) := sB A B - 2*sE A B + sH A B

theorem r_one (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*A*B-A*B*A)ᴴ*A*(A*A*B-A*B*A)).trace.re =
      r₁ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_baaaaab,rotate_baaaaba,rotate_abaaaab,rotate_abaaaba,r₁,sA,sB,sC]
  ring

theorem r_two (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B*A-B*A*A)ᴴ*A*(A*B*A-B*A*A)).trace.re =
      r₂ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_abaaaba,rotate_abaabaa,rotate_aabaaba,rotate_aababaa,r₂,sC,sB]
  ring

theorem r_three (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B*B-B*A*B)ᴴ*A*(A*B*B-B*A*B)).trace.re =
      r₃ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_bbaaabb,rotate_bbaabab,rotate_babaabb,rotate_bababab,r₃,sD,sE,
    sG]
  rw [← sR,← sE,reverse_re ha hb]
  ring

theorem r_four (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B*B-B*B*A)ᴴ*A*(A*B*B-B*B*A)).trace.re =
      r₄ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_bbaaabb,rotate_bbaabba,rotate_abbaabb,rotate_abbabba,r₄,sD,sF]
  ring

set_option maxHeartbeats 850000 in
theorem r_five (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((B*A*A-B*B*A)ᴴ*(A+B)*(B*A*A-B*B*A)).trace.re +
      ((B*A*A+B*B*A)ᴴ*(A-B)*(B*A*A+B*B*A)).trace.re =
      2*r₅ A B := by
  simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_mul,ha.eq,hb.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,trace_sub,Complex.sub_re,trace_add,Complex.add_re,
    rotate_aababaa,rotate_aabbbba,rotate_abbbbaa,rotate_abbabba,r₅,sB,sD,sF]
  ring

theorem r_six (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((B*A*B-B*B*A)ᴴ*A*(B*A*B-B*B*A)).trace.re =
      r₆ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_bababab,rotate_bababba,rotate_abbabab,rotate_abbabba,r₆,sG,sF]
  ring

set_option maxHeartbeats 850000 in
theorem r_seven (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((B*A*B-B*B*B)ᴴ*(A+B)*(B*A*B-B*B*B)).trace.re +
      ((B*A*B+B*B*B)ᴴ*(A-B)*(B*A*B+B*B*B)).trace.re =
      2*r₇ A B := by
  simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_mul,ha.eq,hb.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,trace_sub,Complex.sub_re,trace_add,Complex.add_re,
    rotate_bababab,rotate_babbbbb,rotate_bbbbbab,rotate_bbbabbb,r₇,sG,sH]
  ring

theorem r_sum (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((B*A*A+B*B*B)ᴴ*A*(B*A*A+B*B*B)).trace.re =
      sB A B + 2*sE A B + sH A B := by
  simp only [conjTranspose_add,conjTranspose_mul,ha.eq,hb.eq,Matrix.add_mul,
    Matrix.mul_add,← Matrix.mul_assoc,trace_add,Complex.add_re,
    rotate_aababaa,rotate_bbbabaa,rotate_bbbabbb,sB,sE,sH]
  rw [← sR,← sE,reverse_re ha hb]
  ring

end

end FormalResearch.Quantum.Renyi
