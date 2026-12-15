import FormalResearch.Quantum.SixWalsh

/-!
# Two complete symmetric cubic Gram forms

The six real coefficients need not be fixed in advance. In
particular they can depend on both prices. Only cyclicity and
Hermiticity enter the two sum-of-squares identities.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def cubicGram (l : Spectrum) (a b c : ℝ) :=
  a^2*l.h + 4*a*b*l.u + 2*a*c*l.v + 2*b^2*(l.x+l.z) + 4*b*c*l.y + c^2*l.z

def reverseGram (l : Spectrum) (a b c : ℝ) :=
  a^2*l.q + 4*a*b*l.x + 2*a*c*l.y + 2*b^2*(l.u+l.w) + 4*b*c*l.v + c^2*l.w

def cubic (A B : Sq ι) (a b c : ℝ) :=
  a • (A*A*A) + b • (A*B*B+B*B*A) + c • (B*A*B)

set_option maxHeartbeats 1300000 in
theorem cubic_identity (ha : A.IsHermitian) (hb : B.IsHermitian) (a b c : ℝ) :
    ((cubic A B a b c)ᴴ*cubic A B a b c).trace.re = cubicGram (portrait A B) a b c := by
  simp only [cubic,cubicGram,portrait,pow_succ,pow_zero,Matrix.one_mul,
    conjTranspose_add,conjTranspose_mul,conjTranspose_smul,star_trivial,
    ha.eq,hb.eq,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul,
    rotate_bbaabb,rotate_bbabab,rotate_bbabba,rotate_bbaaaa,rotate_bababb,
    rotate_babbab,rotate_babbba,rotate_babaaa,rotate_abbbab,rotate_abbbba,
    rotate_abbaaa,rotate_aaabba,sixU,sixV,sixX,sixY,sixZ]
  ring

theorem cubic_swap (A B : Sq ι) (a b c : ℝ) :
    cubicGram (portrait B A) a b c = reverseGram (portrait A B) a b c := by
  simp only [cubicGram,reverseGram,portrait,pow_succ,pow_zero,Matrix.one_mul,
    sixU,sixV,sixW,sixX,sixY,sixZ,sixQ,rotate_bbbbaa,rotate_bbbaba,rotate_bbaaaa,
    rotate_babaaa,rotate_baabaa,rotate_bbabba]

theorem cubic_nonneg (ha : A.IsHermitian) (hb : B.IsHermitian) (a b c : ℝ) :
    0 ≤ cubicGram (portrait A B) a b c := by
  rw [← cubic_identity ha hb]
  exact (gram_nonneg _).1

theorem reverse_nonneg (ha : A.IsHermitian) (hb : B.IsHermitian) (a b c : ℝ) :
    0 ≤ reverseGram (portrait A B) a b c := by
  rw [← cubic_swap]
  exact cubic_nonneg hb ha a b c

end FormalResearch.Quantum.Renyi.Lower.Six
