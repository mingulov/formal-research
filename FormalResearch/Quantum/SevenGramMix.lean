import FormalResearch.Quantum.SevenOffset

/-!
# Positive mixed cubes

A mixed-parity Gram certificate uses the two separate weights A+B
and A−B. Averaging cancels the opposite-parity signs.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem Side.weighted_mix {p : ℝ} (s : Side A B p) (X Y : Sq ι) :
    0 ≤ (Xᴴ*A*X).trace.re + (Yᴴ*A*Y).trace.re +
      (Xᴴ*B*Y).trace.re + (Yᴴ*B*X).trace.re := by
  have g := add_nonneg (weighted_gram s.plus (X+Y)).1 (weighted_gram s.minus (X-Y)).1
  simp only [conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re] at g
  linarith


end FormalResearch.Quantum.Renyi.Lower.Seven

