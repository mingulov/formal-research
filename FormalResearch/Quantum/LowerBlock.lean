import FormalResearch.Quantum.LowerMixed

/-!
# Block duality for the order-four lower bound

The diagonal matrix has blocks X = A+B and Y = A−B. The two
off-diagonal blocks of its contrast are UV and VU, for positive
square roots of X and Y. Retain the normalization explicitly.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι]

def off (U V : Sq ι) : Sq (ι ⊕ ι) := fromBlocks 0 (U*V) (V*U) 0

theorem off_hermitian {U V : Sq ι} (a : U.IsHermitian) (b : V.IsHermitian) :
    (off U V).IsHermitian := by
  rw [IsHermitian,off,fromBlocks_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    a.eq,b.eq,conjTranspose_zero]

theorem dual_h (P Q : Sq ι) :
    w (cq P Q) = w P + w Q := by
  unfold w
  have t : cq P Q*cq P Q*cq P Q*cq P Q = cq (P*P*P*P) (Q*Q*Q*Q) := by
    simp [cq,fromBlocks_multiply]
  rw [t,cq_trace,trace_add,Complex.add_re]

theorem dual_u {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    u (cq P Q) (off U V) = (P*P*P*Q).trace.re + (Q*Q*Q*P).trace.re := by
  have e : cq P Q*cq P Q*off U V*off U V =
      cq (P*P*(U*V)*(V*U)) (Q*Q*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [u,e,cq_trace,trace_add,Complex.add_re,← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem dual_v {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    v (cq P Q) (off U V) = 2*(P*P*Q*Q).trace.re := by
  have e : cq P Q*off U V*cq P Q*off U V =
      cq (P*(U*V)*Q*(V*U)) (Q*(V*U)*P*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [v,e,cq_trace,trace_add,Complex.add_re,two_mul]
  conv_rhs => rhs; rw [← (rotations P Q).2.1]
  rw [← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem dual_w {U V : Sq ι} (p : U*U = P) (q : V*V = Q) :
    w (off U V) = 2*(P*Q*P*Q).trace.re := by
  have e : off U V*off U V*off U V*off U V =
      cq (U*V*(V*U)*(U*V)*(V*U)) (V*U*(U*V)*(V*U)*(U*V)) := by
    simp [cq,off,fromBlocks_multiply]
  rw [w,e,cq_trace,trace_add,Complex.add_re,two_mul]
  conv_rhs => rhs; rw [← (rotations P Q).2.2.2]
  rw [← p,← q]
  apply congrArg₂ (· + ·) <;> simp only [← Matrix.mul_assoc] <;> rw [trace_mul_cycle] <;>
    simp only [← Matrix.mul_assoc]

theorem expand_dual_h (A B : Sq ι) :
    w (A+B) + w (A-B) = 2*(w A+moment A B) := by
  obtain ⟨a,b,c,d⟩ := rotations A B
  simp only [w,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re,a,b,c,d,moment,u,v]
  ring

theorem expand_dual_u (A B : Sq ι) :
    ((A+B)*(A+B)*(A+B)*(A-B)).trace.re + ((A-B)*(A-B)*(A-B)*(A+B)).trace.re =
      2*(w A-w B) := by
  obtain ⟨a,b,c,d⟩ := rotations A B
  simp only [w,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re,a,b,c,d]
  ring

theorem odd_words (A B : Sq ι) :
    (B*A*A*A).trace = (A*A*A*B).trace ∧ (A*B*A*A).trace = (A*A*A*B).trace ∧
    (A*A*B*A).trace = (A*A*A*B).trace := by
  have p := (cyclic A A A B).symm
  have q := (cyclic B A A A).symm.trans p
  exact ⟨p,q,(cyclic A B A A).symm.trans q⟩

theorem expand_dual_v (A B : Sq ι) :
    ((A+B)*(A+B)*(A-B)*(A-B)).trace.re = w A - 2*v A B + w B := by
  obtain ⟨a,b,c,d⟩ := rotations A B
  obtain ⟨p,q,r⟩ := odd_words A B
  obtain ⟨x,y,z⟩ := odd_words B A
  simp only [w,v,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re,a,b,c,d,p,q,r,x,y,z]
  ring

theorem expand_dual_w (A B : Sq ι) :
    ((A+B)*(A-B)*(A+B)*(A-B)).trace.re = w A - 4*u A B + 2*v A B + w B := by
  obtain ⟨a,b,c,d⟩ := rotations A B
  obtain ⟨p,q,r⟩ := odd_words A B
  obtain ⟨x,y,z⟩ := odd_words B A
  simp only [w,v,u,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
    trace_add,trace_sub,Complex.add_re,Complex.sub_re,a,b,c,d,p,q,r,x,y,z]
  ring

end

end FormalResearch.Quantum.Renyi.Lower
