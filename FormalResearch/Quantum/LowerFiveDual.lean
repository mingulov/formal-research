import FormalResearch.Quantum.LowerHGT
import FormalResearch.Quantum.FifthBEC

/-!
# Block-dual moments at order five

For the fifth-order problem the ordinary weighted Gram estimate
x² ≤ z Tr(A⁵) suffices once also applied to the dual.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem endpoint_cs (ha : A.PosSemidef) (hb : B.IsHermitian) :
    (x A B)^2 ≤ (A^5).trace.re*z A B := by
  have t := weighted_cs ha (Matrix.PosSemidef.one (n := ι) (R := ℂ)) (A*A) (B*B)
  simpa only [Matrix.mul_one,conjTranspose_mul,ha.isHermitian.eq,hb.eq,
    ← Matrix.mul_assoc,rotate_bbabb,pow_succ,pow_zero,Matrix.one_mul,x,z] using t

theorem dual_h (P Q : Sq ι) :
    ((cq P Q)^5).trace.re = (P^5).trace.re + (Q^5).trace.re := by
  have h : (cq P Q)^5 = cq (P^5) (Q^5) := fromBlocks_diagonal_pow _ _ _
  rw [h,cq_trace,trace_add,Complex.add_re]

section
omit [DecidableEq ι]

theorem dual_x {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    x (cq P Q) (off U V) = (P*P*P*P*Q).trace.re + (Q*Q*Q*Q*P).trace.re := by
  have e : cq P Q*cq P Q*cq P Q*off U V*off U V =
      cq (P*P*P*(U*V)*(V*U)) (Q*Q*Q*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [x,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem dual_y {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    y (cq P Q) (off U V) = (P*P*P*Q*Q).trace.re + (Q*Q*Q*P*P).trace.re := by
  have e : cq P Q*cq P Q*off U V*cq P Q*off U V =
      cq (P*P*(U*V)*Q*(V*U)) (Q*Q*(V*U)*P*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [y,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem dual_z {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    z (cq P Q) (off U V) = (P*P*Q*P*Q).trace.re + (Q*Q*P*Q*P).trace.re := by
  have e : cq P Q*off U V*off U V*off U V*off U V =
      cq (P*(U*V)*(V*U)*(U*V)*(V*U)) (Q*(V*U)*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [z,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

end

end FormalResearch.Quantum.Renyi.Lower.Five
