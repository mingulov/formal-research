import FormalResearch.Quantum.SixthWords

/-!
# The order-six expansion and the XOR product

Every class has its reverse as a cyclic translate. Thus each
trace is real and the corresponding real coordinate multiplies.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

theorem six_real (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A*A*A*A*B*B).trace = (sixU A B:ℂ) ∧
    (A*A*A*B*A*B).trace = (sixV A B:ℂ) ∧
    (A*A*B*A*A*B).trace = (sixW A B:ℂ) ∧
    (A*A*B*B*B*B).trace = (sixX A B:ℂ) ∧
    (A*B*A*B*B*B).trace = (sixY A B:ℂ) ∧
    (A*B*B*A*B*B).trace = (sixZ A B:ℂ) ∧
    (B*B*B*B*B*B).trace = (sixQ A B:ℂ) := by
  have real (Z : Sq ι) (h : Zᴴ.trace = Z.trace) : Z.trace = (Z.trace.re : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((trace_conjTranspose Z).symm.trans h)).symm
  refine ⟨real _ ?_,real _ ?_,real _ ?_,real _ ?_,real _ ?_,real _ ?_,real _ ?_⟩ <;>
    simp only [conjTranspose_mul,ha.eq,hb.eq,← Matrix.mul_assoc,
      rotate_bbaaaa,rotate_babaaa,rotate_baabaa,rotate_bbbbaa,rotate_bbbaba,rotate_bbabba]

theorem six_tensor (ha : A.IsHermitian) (hb : B.IsHermitian) (N E : Sq κ) :
    six (A ⊗ₖ N) (B ⊗ₖ E) =
      6*sixU A B*sixU N E +
      6*sixV A B*sixV N E +
      3*sixW A B*sixW N E +
      6*sixX A B*sixX N E +
      6*sixY A B*sixY N E +
      3*sixZ A B*sixZ N E +
      sixQ A B*sixQ N E := by
  obtain ⟨a,b,c,d,e,f,g⟩ := six_real ha hb
  simp only [six,sixU,sixV,sixW,sixX,sixY,sixZ,sixQ,← mul_kronecker_mul,trace_kronecker]
  rw [a,b,c,d,e,f,g]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    sixU,sixV,sixW,sixX,sixY,sixZ,sixQ,mul_assoc]

end

set_option maxHeartbeats 2600000 in
theorem sixth_expand (A B : Sq ι) :
    ((A+B)^6).trace.re + ((A-B)^6).trace.re =
      2*((A^6).trace.re + six A B) := by
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaaab,rotate_bbaaaa,rotate_abbaaa,rotate_aabbaa,rotate_aaabba,
    rotate_baaaba,rotate_abaaab,rotate_babaaa,rotate_ababaa,rotate_aababa,
    rotate_baabaa,rotate_abaaba,rotate_baabbb,rotate_bbaabb,rotate_bbbaab,
    rotate_bbbbaa,rotate_abbbba,rotate_bababb,rotate_bbabab,rotate_bbbaba,
    rotate_abbbab,rotate_babbba,rotate_babbab,rotate_bbabba,
    six,sixU,sixV,sixW,sixX,sixY,sixZ,sixQ]
  ring

theorem sixth_k (hp : P.PosSemidef) (hq : Q.PosSemidef) (tr : (P+Q).trace = 1) :
    k 6 (cq P Q) = (1 + six (total 6 P Q) (bias 6 P Q))/32 := by
  have a := k_coordinates 6 P Q
  rw [sixth_expand,total_norm 6 (by decide) hp hq tr] at a
  linarith

end FormalResearch.Quantum.Renyi
