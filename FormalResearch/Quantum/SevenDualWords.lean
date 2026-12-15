import FormalResearch.Quantum.SevenDual

/-!
# All nine nonconstant coordinates of the block dual

In each trace a contrast swaps the current sign. Rotating the final
square root to the front leaves seven signed letters.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


section
omit [DecidableEq ι]

theorem raw_sA {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sA (cq P Q) (off U V) = (P*P*P*P*P*P*Q).trace.re + (Q*Q*Q*Q*Q*Q*P).trace.re := by
  have e : cq P Q*cq P Q*cq P Q*cq P Q*cq P Q*off U V*off U V =
      cq (P*P*P*P*P*(U*V)*(V*U)) (Q*Q*Q*Q*Q*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sA,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sB {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sB (cq P Q) (off U V) = (P*P*P*P*P*Q*Q).trace.re + (Q*Q*Q*Q*Q*P*P).trace.re := by
  have e : cq P Q*cq P Q*cq P Q*cq P Q*off U V*cq P Q*off U V =
      cq (P*P*P*P*(U*V)*Q*(V*U)) (Q*Q*Q*Q*(V*U)*P*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sB,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sC {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sC (cq P Q) (off U V) = (P*P*P*P*Q*Q*Q).trace.re + (Q*Q*Q*Q*P*P*P).trace.re := by
  have e : cq P Q*cq P Q*cq P Q*off U V*cq P Q*cq P Q*off U V =
      cq (P*P*P*(U*V)*Q*Q*(V*U)) (Q*Q*Q*(V*U)*P*P*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sC,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sD {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sD (cq P Q) (off U V) = (P*P*P*P*Q*P*Q).trace.re + (Q*Q*Q*Q*P*Q*P).trace.re := by
  have e : cq P Q*cq P Q*cq P Q*off U V*off U V*off U V*off U V =
      cq (P*P*P*(U*V)*(V*U)*(U*V)*(V*U)) (Q*Q*Q*(V*U)*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sD,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sE {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sE (cq P Q) (off U V) = (P*P*P*Q*Q*P*Q).trace.re + (Q*Q*Q*P*P*Q*P).trace.re := by
  have e : cq P Q*cq P Q*off U V*cq P Q*off U V*off U V*off U V =
      cq (P*P*(U*V)*Q*(V*U)*(U*V)*(V*U)) (Q*Q*(V*U)*P*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sE,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sF {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sF (cq P Q) (off U V) = (P*P*P*Q*P*P*Q).trace.re + (Q*Q*Q*P*Q*Q*P).trace.re := by
  have e : cq P Q*cq P Q*off U V*off U V*cq P Q*off U V*off U V =
      cq (P*P*(U*V)*(V*U)*P*(U*V)*(V*U)) (Q*Q*(V*U)*(U*V)*Q*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sF,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sG {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sG (cq P Q) (off U V) = (P*P*Q*Q*P*P*Q).trace.re + (Q*Q*P*P*Q*Q*P).trace.re := by
  have e : cq P Q*off U V*cq P Q*off U V*cq P Q*off U V*off U V =
      cq (P*(U*V)*Q*(V*U)*P*(U*V)*(V*U)) (Q*(V*U)*P*(U*V)*Q*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sG,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sH {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sH (cq P Q) (off U V) = (P*P*Q*P*Q*P*Q).trace.re + (Q*Q*P*Q*P*Q*P).trace.re := by
  have e : cq P Q*off U V*off U V*off U V*off U V*off U V*off U V =
      cq (P*(U*V)*(V*U)*(U*V)*(V*U)*(U*V)*(V*U)) (Q*(V*U)*(U*V)*(V*U)*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sH,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sI {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sI (cq P Q) (off U V) = (P*P*P*Q*Q*P*Q).trace.im + (Q*Q*Q*P*P*Q*P).trace.im := by
  have e : cq P Q*cq P Q*off U V*cq P Q*off U V*off U V*off U V =
      cq (P*P*(U*V)*Q*(V*U)*(U*V)*(V*U)) (Q*Q*(V*U)*P*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sI,e,cq_trace,trace_add,Complex.add_im,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

end


end FormalResearch.Quantum.Renyi.Lower.Seven

