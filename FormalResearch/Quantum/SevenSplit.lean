import FormalResearch.Quantum.SevenSpectrum

/-!
# Parity-sensitive product expansion

Pair opposite sign words before expanding the trace. Every odd
subset cancels, leaving only the even necklaces.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


section
omit [DecidableEq ι]

structure Split (P Q A B : Sq ι) : Prop where
  left : P = A+B
  right : Q = A-B

omit [Fintype ι] in
theorem start (A B : Sq ι) : Split (A+B) (A-B) A B := ⟨rfl,rfl⟩

theorem Split.plus (h : Split P Q A B) (X Y : Sq ι) :
    Split (P*(X+Y)) (Q*(X-Y)) (A*X+B*Y) (B*X+A*Y) := by
  rw [h.left,h.right]
  constructor <;> simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub] <;> abel

theorem Split.minus (h : Split P Q A B) (X Y : Sq ι) :
    Split (P*(X-Y)) (Q*(X+Y)) (A*X-B*Y) (B*X-A*Y) := by
  rw [h.left,h.right]
  constructor <;> simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub] <;> abel

theorem Split.re (h : Split P Q A B) : P.trace.re + Q.trace.re = 2*A.trace.re := by
  rw [h.left,h.right,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring

theorem Split.im (h : Split P Q A B) : P.trace.im + Q.trace.im = 2*A.trace.im := by
  rw [h.left,h.right,trace_add,trace_sub,Complex.add_im,Complex.sub_im]
  ring

end


end FormalResearch.Quantum.Renyi.Lower.Seven

