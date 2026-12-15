import FormalResearch.Quantum.SeventhGram

/-!
# A two-phase bound on the chiral trace

The imaginary part of AABABBB cannot be discarded. The weighted
Gram form of the phase difference U±iV bounds four times its
absolute value by a real functional.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι]

theorem phase_trace (ha : A.IsHermitian) (U V : Sq ι) :
    ((U + Complex.I • V)ᴴ*A*(U + Complex.I • V)).trace.re =
      (Uᴴ*A*U).trace.re + (Vᴴ*A*V).trace.re - 2*(Uᴴ*A*V).trace.im := by
  have e : (Vᴴ*A*U).trace = star (Uᴴ*A*V).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,ha.eq,Matrix.mul_assoc]
  simp only [conjTranspose_add,conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,e,
    Complex.star_def,Complex.conj_I,Complex.add_re,neg_mul,Complex.neg_re,
    Complex.add_im,Complex.neg_im,Complex.I_mul_re,Complex.I_mul_im,Complex.conj_im]
  ring

def phaseU (A B : Sq ι) := B*B*B-A*B*A
def phaseV (A B : Sq ι) := B*A*A-A*B*A

theorem phase_sum (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((phaseU A B)ᴴ*A*phaseU A B).trace.re +
      ((phaseV A B)ᴴ*A*phaseV A B).trace.re = chiral A B := by
  simp only [phaseU,phaseV,conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_bbbabbb,rotate_bbbaaba,rotate_abaabbb,rotate_abaabaa,rotate_aababaa,
    rotate_aabaaba,rotate_abaaaba,chiral,sB,sE,sH]
  rw [← sR,← sE,reverse_re ha hb]
  ring

theorem phase_im (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((phaseU A B)ᴴ*A*phaseV A B).trace.im = -2*sI A B := by
  obtain ⟨_,_,c,_⟩ := seven_real ha hb
  simp only [phaseU,phaseV,conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_im,
    rotate_bbbabaa,rotate_bbbaaba,rotate_abaabaa,rotate_abaaaba]
  rw [reverse_pair ha hb,c]
  simp only [Complex.star_def,Complex.conj_im,Complex.ofReal_im,sI]
  ring

end

theorem chiral_bound (ha : A.PosSemidef) (hb : B.IsHermitian) :
    0 ≤ chiral A B + 4*sI A B ∧ 0 ≤ chiral A B - 4*sI A B := by
  have p := (weighted_gram ha (phaseU A B + Complex.I • phaseV A B)).1
  have q := (weighted_gram ha (phaseU A B + Complex.I • (-phaseV A B))).1
  rw [phase_trace ha.isHermitian,phase_sum ha.isHermitian hb,phase_im ha.isHermitian hb] at p
  rw [phase_trace ha.isHermitian,conjTranspose_neg,Matrix.neg_mul,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,Matrix.mul_neg,trace_neg,Complex.neg_im,
    phase_sum ha.isHermitian hb,phase_im ha.isHermitian hb] at q
  constructor <;> linarith

end FormalResearch.Quantum.Renyi
