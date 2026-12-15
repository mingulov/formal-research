import FormalResearch.Quantum.LowerFiveDual

/-!
# Expanding the swapped coordinates at order five

The differences x−y and y−z exchange under the block dual,
with the same scalar multiplier 4/p for each.
The mixed terms in the two products cancel by parity.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

set_option maxHeartbeats 800000 in
theorem expand_dual_x (A B : Sq ι) :
    ((A+B)*(A+B)*(A+B)*(A+B)*(A-B)).trace.re + ((A-B)*(A-B)*(A-B)*(A-B)*(A+B)).trace.re =
      2*((A^5).trace.re+(x A B+y A B-3*z A B)) := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaab,rotate_bbaaa,rotate_abbaa,rotate_aabba,
    rotate_baaba,rotate_abaab,rotate_babaa,rotate_ababa,
    rotate_babbb,rotate_bbabb,rotate_bbbab,rotate_bbbba,x,y,z]
  ring

set_option maxHeartbeats 800000 in
theorem expand_dual_y (A B : Sq ι) :
    ((A+B)*(A+B)*(A+B)*(A-B)*(A-B)).trace.re + ((A-B)*(A-B)*(A-B)*(A+B)*(A+B)).trace.re =
      2*((A^5).trace.re+(x A B-3*y A B+z A B)) := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaab,rotate_bbaaa,rotate_abbaa,rotate_aabba,
    rotate_baaba,rotate_abaab,rotate_babaa,rotate_ababa,
    rotate_babbb,rotate_bbabb,rotate_bbbab,rotate_bbbba,x,y,z]
  ring

set_option maxHeartbeats 800000 in
theorem expand_dual_z (A B : Sq ι) :
    ((A+B)*(A+B)*(A-B)*(A+B)*(A-B)).trace.re + ((A-B)*(A-B)*(A+B)*(A-B)*(A+B)).trace.re =
      2*((A^5).trace.re+(-3*x A B+y A B+z A B)) := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaab,rotate_bbaaa,rotate_abbaa,rotate_aabba,
    rotate_baaba,rotate_abaab,rotate_babaa,rotate_ababa,
    rotate_babbb,rotate_bbabb,rotate_bbbab,rotate_bbbba,x,y,z]
  ring


end FormalResearch.Quantum.Renyi.Lower.Five
