import FormalResearch.Quantum.LowerSixPureSharp

/-!
# All seven coordinates of the block dual

Each B swaps the current sign. Rotating the final square root to the
front leaves a cyclic product of six signed letters.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι]

theorem raw_sixU {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sixU (cq P Q) (off U V) = (P*P*P*P*P*Q).trace.re + (Q*Q*Q*Q*Q*P).trace.re := by
  have e : cq P Q*cq P Q*cq P Q*cq P Q*off U V*off U V =
      cq (P*P*P*P*(U*V)*(V*U)) (Q*Q*Q*Q*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sixU,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sixV {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sixV (cq P Q) (off U V) = (P*P*P*P*Q*Q).trace.re + (Q*Q*Q*Q*P*P).trace.re := by
  have e : cq P Q*cq P Q*cq P Q*off U V*cq P Q*off U V =
      cq (P*P*P*(U*V)*Q*(V*U)) (Q*Q*Q*(V*U)*P*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sixV,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sixW {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sixW (cq P Q) (off U V) = (P*P*P*Q*Q*Q).trace.re + (Q*Q*Q*P*P*P).trace.re := by
  have e : cq P Q*cq P Q*off U V*cq P Q*cq P Q*off U V =
      cq (P*P*(U*V)*Q*Q*(V*U)) (Q*Q*(V*U)*P*P*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sixW,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sixX {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sixX (cq P Q) (off U V) = (P*P*P*Q*P*Q).trace.re + (Q*Q*Q*P*Q*P).trace.re := by
  have e : cq P Q*cq P Q*off U V*off U V*off U V*off U V =
      cq (P*P*(U*V)*(V*U)*(U*V)*(V*U)) (Q*Q*(V*U)*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sixX,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sixY {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sixY (cq P Q) (off U V) = (P*P*Q*Q*P*Q).trace.re + (Q*Q*P*P*Q*P).trace.re := by
  have e : cq P Q*off U V*cq P Q*off U V*off U V*off U V =
      cq (P*(U*V)*Q*(V*U)*(U*V)*(V*U)) (Q*(V*U)*P*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sixY,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sixZ {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sixZ (cq P Q) (off U V) = (P*P*Q*P*P*Q).trace.re + (Q*Q*P*Q*Q*P).trace.re := by
  have e : cq P Q*off U V*off U V*cq P Q*off U V*off U V =
      cq (P*(U*V)*(V*U)*P*(U*V)*(V*U)) (Q*(V*U)*(U*V)*Q*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sixZ,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem raw_sixQ {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    sixQ (cq P Q) (off U V) = (P*Q*P*Q*P*Q).trace.re + (Q*P*Q*P*Q*P).trace.re := by
  have e : off U V*off U V*off U V*off U V*off U V*off U V =
      cq ((U*V)*(V*U)*(U*V)*(V*U)*(U*V)*(V*U)) ((V*U)*(U*V)*(V*U)*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [sixQ,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

end

end FormalResearch.Quantum.Renyi.Lower.Six
