import FormalResearch.Quantum.SevenSplit

/-!
# Alternating words and the imaginary component

Pair opposite starting signs to cancel every odd subset. Use cyclicity
and the adjoint, without assuming any trace is real by default.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open Six (diagDual biasDual)
variable {p : ℝ}

set_option maxHeartbeats 1350000 in
set_option maxRecDepth 3000 in
theorem Side.walsh_G (s : Side A B p) :
    sG (diagDual A B) (biasDual A B) = 2*(portrait A B).walsh.g := by
  rw [diagDual,biasDual,raw_sG (CFC.sqrt_mul_sqrt_self _ s.plus.nonneg)
    (CFC.sqrt_mul_sqrt_self _ s.minus.nonneg),
    (((((((start A B).plus A B).minus A B).minus A B).plus A B).plus A B).minus A B).re,Spectrum.walsh,portrait]
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  simp only [
    rotate_baaaaab (A := A) (B := B),rotate_bbaaaaa (A := A) (B := B),rotate_abbaaaa (A := A) (B := B),rotate_aabbaaa (A := A) (B := B),rotate_aaabbaa (A := A) (B := B),
    rotate_aaaabba (A := A) (B := B),rotate_baaaaba (A := A) (B := B),rotate_abaaaab (A := A) (B := B),rotate_babaaaa (A := A) (B := B),rotate_ababaaa (A := A) (B := B),
    rotate_aababaa (A := A) (B := B),rotate_aaababa (A := A) (B := B),rotate_baaabaa (A := A) (B := B),rotate_abaaaba (A := A) (B := B),rotate_aabaaab (A := A) (B := B),
    rotate_baabaaa (A := A) (B := B),rotate_abaabaa (A := A) (B := B),rotate_aabaaba (A := A) (B := B),rotate_baaabbb (A := A) (B := B),rotate_bbaaabb (A := A) (B := B),
    rotate_bbbaaab (A := A) (B := B),rotate_bbbbaaa (A := A) (B := B),rotate_abbbbaa (A := A) (B := B),rotate_aabbbba (A := A) (B := B),rotate_baababb (A := A) (B := B),
    rotate_bbaabab (A := A) (B := B),rotate_bbbaaba (A := A) (B := B),rotate_abbbaab (A := A) (B := B),rotate_babbbaa (A := A) (B := B),rotate_ababbba (A := A) (B := B),
    rotate_baabbab (A := A) (B := B),rotate_bbaabba (A := A) (B := B),rotate_abbaabb (A := A) (B := B),rotate_babbaab (A := A) (B := B),rotate_bbabbaa (A := A) (B := B),
    rotate_abbabba (A := A) (B := B),rotate_bababab (A := A) (B := B),rotate_bbababa (A := A) (B := B),rotate_abbabab (A := A) (B := B),rotate_babbaba (A := A) (B := B),
    rotate_ababbab (A := A) (B := B),rotate_bababba (A := A) (B := B),rotate_babbbbb (A := A) (B := B),rotate_bbabbbb (A := A) (B := B),rotate_bbbabbb (A := A) (B := B),
    rotate_bbbbabb (A := A) (B := B),rotate_bbbbbab (A := A) (B := B),rotate_bbbbbba (A := A) (B := B),rotate_baabbba (A := A) (B := B),rotate_abaabbb (A := A) (B := B),
    rotate_babaabb (A := A) (B := B),rotate_bbabaab (A := A) (B := B),rotate_bbbabaa (A := A) (B := B),rotate_abbbaba (A := A) (B := B),reverse_pair s.a s.b,Complex.star_def,Complex.conj_re,
    sA,sB,sC,sD,sE,sF,sG,sH]
  ring

set_option maxHeartbeats 1350000 in
set_option maxRecDepth 3000 in
theorem Side.walsh_H (s : Side A B p) :
    sH (diagDual A B) (biasDual A B) = 2*(portrait A B).walsh.q := by
  rw [diagDual,biasDual,raw_sH (CFC.sqrt_mul_sqrt_self _ s.plus.nonneg)
    (CFC.sqrt_mul_sqrt_self _ s.minus.nonneg),
    (((((((start A B).plus A B).minus A B).plus A B).minus A B).plus A B).minus A B).re,Spectrum.walsh,portrait]
  simp only [pow_succ,pow_zero,Matrix.one_mul,Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  simp only [
    rotate_baaaaab (A := A) (B := B),rotate_bbaaaaa (A := A) (B := B),rotate_abbaaaa (A := A) (B := B),rotate_aabbaaa (A := A) (B := B),rotate_aaabbaa (A := A) (B := B),
    rotate_aaaabba (A := A) (B := B),rotate_baaaaba (A := A) (B := B),rotate_abaaaab (A := A) (B := B),rotate_babaaaa (A := A) (B := B),rotate_ababaaa (A := A) (B := B),
    rotate_aababaa (A := A) (B := B),rotate_aaababa (A := A) (B := B),rotate_baaabaa (A := A) (B := B),rotate_abaaaba (A := A) (B := B),rotate_aabaaab (A := A) (B := B),
    rotate_baabaaa (A := A) (B := B),rotate_abaabaa (A := A) (B := B),rotate_aabaaba (A := A) (B := B),rotate_baaabbb (A := A) (B := B),rotate_bbaaabb (A := A) (B := B),
    rotate_bbbaaab (A := A) (B := B),rotate_bbbbaaa (A := A) (B := B),rotate_abbbbaa (A := A) (B := B),rotate_aabbbba (A := A) (B := B),rotate_baababb (A := A) (B := B),
    rotate_bbaabab (A := A) (B := B),rotate_bbbaaba (A := A) (B := B),rotate_abbbaab (A := A) (B := B),rotate_babbbaa (A := A) (B := B),rotate_ababbba (A := A) (B := B),
    rotate_baabbab (A := A) (B := B),rotate_bbaabba (A := A) (B := B),rotate_abbaabb (A := A) (B := B),rotate_babbaab (A := A) (B := B),rotate_bbabbaa (A := A) (B := B),
    rotate_abbabba (A := A) (B := B),rotate_bababab (A := A) (B := B),rotate_bbababa (A := A) (B := B),rotate_abbabab (A := A) (B := B),rotate_babbaba (A := A) (B := B),
    rotate_ababbab (A := A) (B := B),rotate_bababba (A := A) (B := B),rotate_babbbbb (A := A) (B := B),rotate_bbabbbb (A := A) (B := B),rotate_bbbabbb (A := A) (B := B),
    rotate_bbbbabb (A := A) (B := B),rotate_bbbbbab (A := A) (B := B),rotate_bbbbbba (A := A) (B := B),rotate_baabbba (A := A) (B := B),rotate_abaabbb (A := A) (B := B),
    rotate_babaabb (A := A) (B := B),rotate_bbabaab (A := A) (B := B),rotate_bbbabaa (A := A) (B := B),rotate_abbbaba (A := A) (B := B),reverse_pair s.a s.b,Complex.star_def,Complex.conj_re,
    sA,sB,sC,sD,sE,sF,sG,sH]
  ring

set_option maxHeartbeats 1350000 in
set_option maxRecDepth 3000 in
theorem Side.walsh_I (s : Side A B p) :
    sI (diagDual A B) (biasDual A B) = 2*(portrait A B).walsh.i := by
  rw [diagDual,biasDual,raw_sI (CFC.sqrt_mul_sqrt_self _ s.plus.nonneg)
    (CFC.sqrt_mul_sqrt_self _ s.minus.nonneg),
    (((((((start A B).plus A B).plus A B).minus A B).minus A B).plus A B).minus A B).im,Spectrum.walsh,portrait]
  simp only [Matrix.add_mul,Matrix.sub_mul,trace_add,trace_sub,Complex.add_im,Complex.sub_im]
  simp only [
    rotate_baaaaab (A := A) (B := B),rotate_bbaaaaa (A := A) (B := B),rotate_abbaaaa (A := A) (B := B),rotate_aabbaaa (A := A) (B := B),rotate_aaabbaa (A := A) (B := B),
    rotate_aaaabba (A := A) (B := B),rotate_baaaaba (A := A) (B := B),rotate_abaaaab (A := A) (B := B),rotate_babaaaa (A := A) (B := B),rotate_ababaaa (A := A) (B := B),
    rotate_aababaa (A := A) (B := B),rotate_aaababa (A := A) (B := B),rotate_baaabaa (A := A) (B := B),rotate_abaaaba (A := A) (B := B),rotate_aabaaab (A := A) (B := B),
    rotate_baabaaa (A := A) (B := B),rotate_abaabaa (A := A) (B := B),rotate_aabaaba (A := A) (B := B),rotate_baaabbb (A := A) (B := B),rotate_bbaaabb (A := A) (B := B),
    rotate_bbbaaab (A := A) (B := B),rotate_bbbbaaa (A := A) (B := B),rotate_abbbbaa (A := A) (B := B),rotate_aabbbba (A := A) (B := B),rotate_baababb (A := A) (B := B),
    rotate_bbaabab (A := A) (B := B),rotate_bbbaaba (A := A) (B := B),rotate_abbbaab (A := A) (B := B),rotate_babbbaa (A := A) (B := B),rotate_ababbba (A := A) (B := B),
    rotate_baabbab (A := A) (B := B),rotate_bbaabba (A := A) (B := B),rotate_abbaabb (A := A) (B := B),rotate_babbaab (A := A) (B := B),rotate_bbabbaa (A := A) (B := B),
    rotate_abbabba (A := A) (B := B),rotate_bababab (A := A) (B := B),rotate_bbababa (A := A) (B := B),rotate_abbabab (A := A) (B := B),rotate_babbaba (A := A) (B := B),
    rotate_ababbab (A := A) (B := B),rotate_bababba (A := A) (B := B),rotate_babbbbb (A := A) (B := B),rotate_bbabbbb (A := A) (B := B),rotate_bbbabbb (A := A) (B := B),
    rotate_bbbbabb (A := A) (B := B),rotate_bbbbbab (A := A) (B := B),rotate_bbbbbba (A := A) (B := B),rotate_baabbba (A := A) (B := B),rotate_abaabbb (A := A) (B := B),
    rotate_babaabb (A := A) (B := B),rotate_bbabaab (A := A) (B := B),rotate_bbbabaa (A := A) (B := B),rotate_abbbaba (A := A) (B := B),reverse_pair s.a s.b,Complex.star_def,Complex.conj_im,
    sI]
  obtain ⟨a,b,c,d,f,g,h⟩ := seven_real s.a s.b
  have t := Complex.conj_eq_iff_re.mp ((trace_conjTranspose _).symm.trans
    (congrArg Matrix.trace (s.a.pow 7).eq))
  simp only [pow_succ,pow_zero,Matrix.one_mul] at t
  have ti := congrArg Complex.im t
  rw [Complex.ofReal_im] at ti
  simp only [a,b,c,d,f,g,h,ti.symm,Complex.ofReal_im]
  ring


end FormalResearch.Quantum.Renyi.Lower.Seven

