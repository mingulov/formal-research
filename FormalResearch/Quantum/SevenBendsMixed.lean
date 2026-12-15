import FormalResearch.Quantum.SevenGramMix

/-!
# The mixed moving row and last even row

Each row used below is a nonnegative weighted quadratic form.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}



set_option maxHeartbeats 1300000 in
theorem Side.bend₂ {t : ℝ} (s : Side A B (h t)) :
    0 ≤ bend₂ (delta (portrait A B) t) t := by
  have g := s.weighted_mix (A*B*B+(2:ℝ) • (B*A*B)+B*B*A-(4*t:ℝ) • (A*A*A)) (A*B*A-B*A*A)
  have n := s.norm
  simp only [pow_succ,pow_zero,Matrix.one_mul] at n
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,
    Complex.add_re,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,
    smul_eq_mul,conjTranspose_mul,s.a.eq,s.b.eq,
    ← Matrix.mul_assoc] at g
  simp only [rotate_bbaaaaa (A := A) (B := B),rotate_abbaaaa (A := A) (B := B),
    rotate_aabbaaa (A := A) (B := B),rotate_aaabbaa (A := A) (B := B),
    rotate_aaaabba (A := A) (B := B),rotate_babaaaa (A := A) (B := B),
    rotate_ababaaa (A := A) (B := B),rotate_aababaa (A := A) (B := B),
    rotate_aaababa (A := A) (B := B),rotate_abaaaba (A := A) (B := B),
    rotate_abaabaa (A := A) (B := B),rotate_aabaaba (A := A) (B := B),
    rotate_bbaaabb (A := A) (B := B),rotate_abbbbaa (A := A) (B := B),
    rotate_aabbbba (A := A) (B := B),rotate_bbaabab (A := A) (B := B),
    rotate_babbbaa (A := A) (B := B),rotate_ababbba (A := A) (B := B),
    rotate_bbaabba (A := A) (B := B),rotate_abbaabb (A := A) (B := B),
    rotate_bbabbaa (A := A) (B := B),rotate_abbabba (A := A) (B := B),
    rotate_bababab (A := A) (B := B),rotate_bbababa (A := A) (B := B),
    rotate_abbabab (A := A) (B := B),rotate_babbaba (A := A) (B := B),
    rotate_ababbab (A := A) (B := B),rotate_bababba (A := A) (B := B),
    rotate_babaabb (A := A) (B := B),rotate_abbbaba (A := A) (B := B),
    reverse_pair s.a s.b,Complex.star_def,
    Complex.conj_re,n] at g
  have p := s.price
  simp only [h,seven,sA,sB,sC,sD,sE,sF,sG,sH] at p
  simp only [Seven.bend₂,delta,portrait,sA,sB,sC,sD,sE,sF,sG,sH]
  linarith

set_option maxHeartbeats 1300000 in
theorem Side.bend₃ {t : ℝ} (s : Side A B (h t)) :
    0 ≤ bend₃ (delta (portrait A B) t) t := by
  have g := (weighted_gram s.psd (A*B*B+B*A*B-(2*t:ℝ) • (A*A*A))).1
  have n := s.norm
  simp only [pow_succ,pow_zero,Matrix.one_mul] at n
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,
    Complex.add_re,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,
    smul_eq_mul,conjTranspose_mul,s.a.eq,s.b.eq,
    ← Matrix.mul_assoc] at g
  simp only [rotate_bbaaaaa (A := A) (B := B),rotate_babaaaa (A := A) (B := B),
    rotate_bbaaabb (A := A) (B := B),rotate_bbaabab (A := A) (B := B),
    rotate_bababab (A := A) (B := B),rotate_babaabb (A := A) (B := B),
    reverse_pair s.a s.b,Complex.star_def,
    Complex.conj_re,n] at g
  have p := s.price
  simp only [h,seven,sA,sB,sC,sD,sE,sF,sG,sH] at p
  simp only [Seven.bend₃,delta,portrait,sA,sB,sC,sD,sE,sF,sG,sH]
  linarith


end FormalResearch.Quantum.Renyi.Lower.Seven

