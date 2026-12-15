import FormalResearch.Quantum.SixSpectrum

/-!
# The block change of basis: two contrasts

After pairing opposite signs the odd subset terms cancel. The six-fold
cyclic reductions below need no simultaneous diagonalization.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p : ℝ}

set_option maxHeartbeats 2600000 in
theorem Side.walsh_U (s : Side A B p) :
    sixU (diagDual A B) (biasDual A B) = 2*(portrait A B).walsh.u := by
  rw [diagDual,biasDual,raw_sixU (CFC.sqrt_mul_sqrt_self _ s.plus.nonneg)
    (CFC.sqrt_mul_sqrt_self _ s.minus.nonneg),Spectrum.walsh,portrait]
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaaab,rotate_bbaaaa,rotate_abbaaa,rotate_aabbaa,rotate_aaabba,
    rotate_baaaba,rotate_abaaab,rotate_babaaa,rotate_ababaa,rotate_aababa,
    rotate_baabaa,rotate_abaaba,rotate_baabbb,rotate_bbaabb,rotate_bbbaab,
    rotate_bbbbaa,rotate_abbbba,rotate_bababb,rotate_bbabab,rotate_bbbaba,
    rotate_abbbab,rotate_babbba,rotate_babbab,rotate_bbabba,
    sixU,sixV,sixW,sixX,sixY,sixZ,sixQ]
  ring

set_option maxHeartbeats 2600000 in
theorem Side.walsh_V (s : Side A B p) :
    sixV (diagDual A B) (biasDual A B) = 2*(portrait A B).walsh.v := by
  rw [diagDual,biasDual,raw_sixV (CFC.sqrt_mul_sqrt_self _ s.plus.nonneg)
    (CFC.sqrt_mul_sqrt_self _ s.minus.nonneg),Spectrum.walsh,portrait]
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaaab,rotate_bbaaaa,rotate_abbaaa,rotate_aabbaa,rotate_aaabba,
    rotate_baaaba,rotate_abaaab,rotate_babaaa,rotate_ababaa,rotate_aababa,
    rotate_baabaa,rotate_abaaba,rotate_baabbb,rotate_bbaabb,rotate_bbbaab,
    rotate_bbbbaa,rotate_abbbba,rotate_bababb,rotate_bbabab,rotate_bbbaba,
    rotate_abbbab,rotate_babbba,rotate_babbab,rotate_bbabba,
    sixU,sixV,sixW,sixX,sixY,sixZ,sixQ]
  ring

set_option maxHeartbeats 2600000 in
theorem Side.walsh_W (s : Side A B p) :
    sixW (diagDual A B) (biasDual A B) = 2*(portrait A B).walsh.w := by
  rw [diagDual,biasDual,raw_sixW (CFC.sqrt_mul_sqrt_self _ s.plus.nonneg)
    (CFC.sqrt_mul_sqrt_self _ s.minus.nonneg),Spectrum.walsh,portrait]
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,
    rotate_baaaab,rotate_bbaaaa,rotate_abbaaa,rotate_aabbaa,rotate_aaabba,
    rotate_baaaba,rotate_abaaab,rotate_babaaa,rotate_ababaa,rotate_aababa,
    rotate_baabaa,rotate_abaaba,rotate_baabbb,rotate_bbaabb,rotate_bbbaab,
    rotate_bbbbaa,rotate_abbbba,rotate_bababb,rotate_bbabab,rotate_bbbaba,
    rotate_abbbab,rotate_babbba,rotate_babbab,rotate_bbabba,
    sixU,sixV,sixW,sixX,sixY,sixZ,sixQ]
  ring


end FormalResearch.Quantum.Renyi.Lower.Six
