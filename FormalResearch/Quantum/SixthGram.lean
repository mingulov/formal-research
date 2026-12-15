import FormalResearch.Quantum.SixthWords

/-!
# Six nonnegative coordinates for the degree-six covariance

The trace words have no common total ordering. Instead
change basis modulo constants. All six differences below have Gram
representations; the last two use a symmetrized pair of weights.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι]

def g₁ (A B : Sq ι) := sixZ A B - sixQ A B
def g₂ (A B : Sq ι) := sixU A B - 2*sixX A B + sixQ A B
def g₃ (A B : Sq ι) := sixU A B - 2*sixV A B + sixW A B
def g₄ (A B : Sq ι) := sixX A B - 2*sixY A B + sixZ A B
def g₅ (A B : Sq ι) := sixV A B + sixW A B - sixY A B - sixZ A B
def g₆ (A B : Sq ι) := sixV A B - sixW A B + sixY A B - sixZ A B

def crossGram (X H K : Sq ι) := (Xᴴ*H*X*K).trace.re

set_option maxHeartbeats 850000 in
theorem g_one (hb : B.IsHermitian) :
    crossGram (B*B) (A+B) (A-B) +
      crossGram (B*B) (A-B) (A+B) =
      2*g₁ A B := by
  simp only [crossGram,conjTranspose_mul,hb.eq,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,trace_sub,
    Complex.sub_re,trace_add,Complex.add_re,rotate_bbabba,g₁,sixZ,sixQ]
  ring

theorem g_two (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*A*B-B*B*B)ᴴ*(A*A*B-B*B*B)).trace.re =
      g₂ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_baaaab,rotate_baabbb,rotate_bbbaab,g₂,sixU,sixX,sixQ]
  ring

theorem g_three (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*A*B-A*B*A)ᴴ*(A*A*B-A*B*A)).trace.re =
      g₃ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_baaaab,rotate_baaaba,rotate_abaaab,rotate_abaaba,g₃,sixU,sixV,
    sixW]
  ring

theorem g_four (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B*B-B*A*B)ᴴ*(A*B*B-B*A*B)).trace.re =
      g₄ A B := by
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_bbaabb,rotate_bbabab,rotate_bababb,rotate_babbab,g₄,sixX,sixY,
    sixZ]
  ring

set_option maxHeartbeats 850000 in
theorem g_five (ha : A.IsHermitian) (hb : B.IsHermitian) :
    crossGram (A*B+B*A) (A+B) (A-B) +
      crossGram (A*B+B*A) (A-B) (A+B) =
      4*g₅ A B := by
  simp only [crossGram,conjTranspose_add,conjTranspose_mul,ha.eq,hb.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,trace_sub,Complex.sub_re,trace_add,Complex.add_re,
    rotate_baaaba,rotate_bababb,rotate_baabaa,rotate_babbab,rotate_abaaba,
    rotate_ababaa,rotate_abbbab,g₅,sixV,sixW,sixY,sixZ]
  ring

set_option maxHeartbeats 850000 in
theorem g_six (ha : A.IsHermitian) (hb : B.IsHermitian) :
    crossGram (A*B-B*A) (A+B) (A+B) +
      crossGram (A*B-B*A) (A-B) (A-B) =
      4*g₆ A B := by
  simp only [crossGram,conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,trace_sub,Complex.sub_re,trace_add,Complex.add_re,
    rotate_baaaba,rotate_bababb,rotate_baabaa,rotate_babbab,rotate_abaaba,
    rotate_ababaa,rotate_abbbab,g₆,sixV,sixW,sixY,sixZ]
  ring

theorem g_add (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B*B+B*A*B)ᴴ*(A*B*B+B*A*B)).trace.re =
      sixX A B + 2*sixY A B + sixZ A B := by
  simp only [conjTranspose_add,conjTranspose_mul,ha.eq,hb.eq,Matrix.add_mul,
    Matrix.mul_add,← Matrix.mul_assoc,trace_add,Complex.add_re,
    rotate_bbaabb,rotate_bbabab,rotate_bababb,rotate_babbab,sixX,sixY,sixZ]
  ring

end

theorem cross_nonnegative (hp : P.PosSemidef) (hq : Q.PosSemidef) (X : Sq ι) :
    0 ≤ crossGram X P Q := by
  obtain ⟨U,rfl⟩ := psd_factor hp
  obtain ⟨V,rfl⟩ := psd_factor hq
  have e : ((U*X*Vᴴ)ᴴ*(U*X*Vᴴ)).trace = (Xᴴ*(Uᴴ*U)*X*(Vᴴ*V)).trace := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [← Matrix.mul_assoc]
    rw [trace_mul_comm _ V]
    simp only [Matrix.mul_assoc]
  rw [crossGram,← e]
  exact (gram_nonneg _).1

end FormalResearch.Quantum.Renyi
