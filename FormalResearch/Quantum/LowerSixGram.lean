import FormalResearch.Quantum.SixthProduct

/-!
# Symmetric Gram tests at order six

Average all three locations of the lone letter in each cubic.
The resulting two squares control the first three aggregated
moments, with simultaneous positive commutator corrections.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


section
omit [DecidableEq ι]

def second (A B : Sq ι) := (2*sixU A B+2*sixV A B+sixW A B)/5
def fourth (A B : Sq ι) := (2*sixX A B+2*sixY A B+sixZ A B)/5

def errorA (A B : Sq ι) := 8*sixU A B-2*sixV A B-6*sixW A B
def errorB (A B : Sq ι) := 8*sixX A B-2*sixY A B-6*sixZ A B

def evenCubic (A B : Sq ι) (t : ℝ) :=
  A*B*B+B*A*B+B*B*A-(3*t) • (A*A*A)
def oddCubic (A B : Sq ι) (t : ℝ) :=
  t • (A*A*B+A*B*A+B*A*A)-(3:ℝ) • (B*B*B)

theorem spread_nn (ha : A.IsHermitian) (hb : B.IsHermitian) :
    sixW A B ≤ sixU A B ∧ sixZ A B ≤ sixX A B := by
  have a : ((A*A*B-B*A*A)ᴴ*(A*A*B-B*A*A)).trace.re =
      2*(sixU A B-sixW A B) := by
    simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
      Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
      rotate_baaaab,rotate_baabaa,rotate_aabbaa,sixU,sixW]
    ring
  have b : ((A*B*B-B*B*A)ᴴ*(A*B*B-B*B*A)).trace.re =
      2*(sixX A B-sixZ A B) := by
    simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
      Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
      rotate_bbaabb,rotate_bbabba,rotate_abbbba,sixX,sixZ]
    ring
  exact ⟨by linarith [(gram_nonneg (A*A*B-B*A*A)).1],
    by linarith [(gram_nonneg (A*B*B-B*B*A)).1]⟩

theorem errors_nn (ha : A.IsHermitian) (hb : B.IsHermitian) :
    0 ≤ errorA A B ∧ 0 ≤ errorB A B := by
  obtain ⟨a,b⟩ := spread_nn ha hb
  have g : 0 ≤ g₃ A B := by rw [← g_three ha hb]; exact (gram_nonneg _).1
  have f : 0 ≤ g₄ A B := by rw [← g_four ha hb]; exact (gram_nonneg _).1
  unfold g₃ at g
  unfold g₄ at f
  unfold errorA errorB
  exact ⟨by linarith, by linarith⟩

theorem price_test (ha : A.IsHermitian) (hb : B.IsHermitian) :
    2*sixU A B ≤ (A*A*A*A*A*A).trace.re + sixX A B := by
  have t := (gram_nonneg (A*A*A-A*B*B)).1
  simp only [conjTranspose_sub,conjTranspose_mul,ha.eq,hb.eq,Matrix.sub_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,trace_sub,Complex.sub_re,
    rotate_bbaabb,rotate_bbaaaa] at t
  unfold sixU sixX
  linarith

end

set_option maxHeartbeats 1300000 in
theorem even_identity (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    5*((evenCubic A B t)ᴴ*evenCubic A B t).trace.re + 3*t*errorA A B + errorB A B =
      45*(fourth A B - 2*t*second A B + t^2*(A^6).trace.re) := by
  simp only [evenCubic,pow_succ,pow_zero,Matrix.one_mul,
    conjTranspose_add,conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,star_trivial,
    ha.eq,hb.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,trace_sub,trace_add,trace_smul,
    Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul,
    rotate_bbaabb,rotate_bbabab,rotate_bbabba,rotate_bbaaaa,rotate_bababb,
    rotate_babbab,rotate_babbba,rotate_babaaa,rotate_abbbab,rotate_abbbba,
    rotate_abbaaa,rotate_aaabba,
    second,fourth,errorA,errorB,sixU,sixV,sixW,sixX,sixY,sixZ]
  ring

omit [DecidableEq ι] in
set_option maxHeartbeats 1300000 in
theorem odd_identity (ha : A.IsHermitian) (hb : B.IsHermitian) (t : ℝ) :
    5*((oddCubic A B t)ᴴ*oddCubic A B t).trace.re + 3*t*errorB A B + t^2*errorA A B =
      45*(sixQ A B - 2*t*fourth A B + t^2*second A B) := by
  simp only [oddCubic,
    conjTranspose_add,conjTranspose_sub,conjTranspose_mul,conjTranspose_smul,star_trivial,
    ha.eq,hb.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,trace_sub,trace_add,trace_smul,
    Complex.sub_re,Complex.add_re,Complex.smul_re,smul_eq_mul,
    rotate_baaaab,rotate_baaaba,rotate_baabaa,rotate_baabbb,rotate_abaaab,
    rotate_abaaba,rotate_ababaa,rotate_aababa,rotate_aabbaa,rotate_bbbaab,
    rotate_bbbaba,rotate_bbbbaa,
    second,fourth,errorA,errorB,sixU,sixV,sixW,sixX,sixY,sixZ,sixQ]
  ring

end FormalResearch.Quantum.Renyi.Lower.Six
