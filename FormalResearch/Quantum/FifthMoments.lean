import FormalResearch.Quantum.QuarticEquality

/-!
# The cyclic words at order five

There are three nonconstant necklaces with even B count. The ten
words with two B's split into the adjacent and separated cases.
Each necklace occurs five times.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

def x (A B : Sq ι) := (A*A*A*B*B).trace.re
def y (A B : Sq ι) := (A*A*B*A*B).trace.re
def z (A B : Sq ι) := (A*B*B*B*B).trace.re

def five (A B : Sq ι) := x A B + y A B + z A B

theorem cycle_five (A B C D E : Sq ι) :
    (A*B*C*D*E).trace = (E*A*B*C*D).trace := by
  rw [trace_mul_cycle,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem rotate_baaab :
    (B*A*A*A*B).trace = (A*A*A*B*B).trace :=
  (cycle_five A A A B B).symm

theorem rotate_bbaaa :
    (B*B*A*A*A).trace = (A*A*A*B*B).trace :=
  (cycle_five B A A A B).symm.trans rotate_baaab

theorem rotate_abbaa :
    (A*B*B*A*A).trace = (A*A*A*B*B).trace :=
  (cycle_five B B A A A).symm.trans rotate_bbaaa

theorem rotate_aabba :
    (A*A*B*B*A).trace = (A*A*A*B*B).trace :=
  (cycle_five A B B A A).symm.trans rotate_abbaa

theorem rotate_baaba :
    (B*A*A*B*A).trace = (A*A*B*A*B).trace :=
  (cycle_five A A B A B).symm

theorem rotate_abaab :
    (A*B*A*A*B).trace = (A*A*B*A*B).trace :=
  (cycle_five B A A B A).symm.trans rotate_baaba

theorem rotate_babaa :
    (B*A*B*A*A).trace = (A*A*B*A*B).trace :=
  (cycle_five A B A A B).symm.trans rotate_abaab

theorem rotate_ababa :
    (A*B*A*B*A).trace = (A*A*B*A*B).trace :=
  (cycle_five B A B A A).symm.trans rotate_babaa

theorem rotate_babbb :
    (B*A*B*B*B).trace = (A*B*B*B*B).trace :=
  (cycle_five A B B B B).symm

theorem rotate_bbabb :
    (B*B*A*B*B).trace = (A*B*B*B*B).trace :=
  (cycle_five B A B B B).symm.trans rotate_babbb

theorem rotate_bbbab :
    (B*B*B*A*B).trace = (A*B*B*B*B).trace :=
  (cycle_five B B A B B).symm.trans rotate_bbabb

theorem rotate_bbbba :
    (B*B*B*B*A).trace = (A*B*B*B*B).trace :=
  (cycle_five B B B A B).symm.trans rotate_bbbab

theorem five_real (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A*A*A*B*B).trace = (x A B:ℂ) ∧ (A*A*B*A*B).trace = (y A B:ℂ) ∧
    (A*B*B*B*B).trace = (z A B:ℂ) := by
  have real (Z : Sq ι) (h : Zᴴ.trace = Z.trace) : Z.trace = (Z.trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((trace_conjTranspose Z).symm.trans h)).symm
  refine ⟨real _ ?_,real _ ?_,real _ ?_⟩ <;>
    simp only [conjTranspose_mul,ha.eq,hb.eq,← Matrix.mul_assoc,
      rotate_bbaaa,rotate_babaa,rotate_bbbba]

theorem five_tensor (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    five (A ⊗ₖ N) (B ⊗ₖ E) =
      x A B*x N E + y A B*y N E + z A B*z N E := by
  obtain ⟨a,b,c⟩ := five_real ha hb
  simp only [five,x,y,z,← mul_kronecker_mul,trace_kronecker]
  rw [a,b,c]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,x,y,z]

end

set_option maxHeartbeats 800000 in
theorem fifth_expand (A B : Sq ι) :
    ((A+B)^5).trace.re + ((A-B)^5).trace.re =
      2*((A^5).trace.re + 5*five A B) := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaab,rotate_bbaaa,rotate_abbaa,rotate_aabba,
    rotate_baaba,rotate_abaab,rotate_babaa,rotate_ababa,
    rotate_babbb,rotate_bbabb,rotate_bbbab,rotate_bbbba,five,x,y,z]
  ring

theorem fifth_k (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    k 5 (cq P Q) = (1 + 5*five (total 5 P Q) (bias 5 P Q))/16 := by
  have a := k_coordinates 5 P Q
  rw [fifth_expand,total_norm 5 (by decide) hp hq tr] at a
  linarith

end FormalResearch.Quantum.Renyi
