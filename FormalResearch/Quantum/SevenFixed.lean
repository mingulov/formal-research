import FormalResearch.Quantum.SevenGramMix

/-!
# Three fixed tangent rows

Each row used below is a nonnegative weighted quadratic form.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}



set_option maxHeartbeats 1300000 in
theorem Side.nonneg_d {t : ℝ} (s : Side A B (h t)) :
    0 ≤ (delta (portrait A B) t).d := by
  have g := (weighted_gram s.psd (A*A*B-A*B*A-A*B*A+B*A*A)).1
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,
    Complex.add_re,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,conjTranspose_mul,s.a.eq,
    s.b.eq,← Matrix.mul_assoc] at g
  simp only [rotate_baaaaab (A := A) (B := B),rotate_baaaaba (A := A) (B := B),
    rotate_abaaaab (A := A) (B := B),rotate_aababaa (A := A) (B := B),
    rotate_baaabaa (A := A) (B := B),rotate_abaaaba (A := A) (B := B),
    rotate_aabaaab (A := A) (B := B),rotate_abaabaa (A := A) (B := B),
    rotate_aabaaba (A := A) (B := B)] at g
  simp only [delta,portrait,sA,sB,sC]
  linarith

set_option maxHeartbeats 1300000 in
theorem Side.gramA {t : ℝ} (s : Side A B (h t)) :
    0 ≤ gramA (delta (portrait A B) t) := by
  have g := s.weighted_mix (B*A*B-B*B*A) (B*A*A-A*B*A)
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,
    Complex.sub_re,conjTranspose_mul,s.a.eq,s.b.eq,
    ← Matrix.mul_assoc] at g
  simp only [rotate_aababaa (A := A) (B := B),rotate_abaaaba (A := A) (B := B),
    rotate_abaabaa (A := A) (B := B),rotate_aabaaba (A := A) (B := B),
    rotate_abbbbaa (A := A) (B := B),rotate_aabbbba (A := A) (B := B),
    rotate_babbbaa (A := A) (B := B),rotate_ababbba (A := A) (B := B),
    rotate_abbabba (A := A) (B := B),rotate_bababab (A := A) (B := B),
    rotate_abbabab (A := A) (B := B),rotate_babbaba (A := A) (B := B),
    rotate_ababbab (A := A) (B := B),rotate_bababba (A := A) (B := B),
    rotate_abbbaba (A := A) (B := B),reverse_pair s.a s.b,
    Complex.star_def,Complex.conj_re] at g
  simp only [Seven.gramA,delta,portrait,sB,sC,sD,sE,sF,sG]
  linarith

set_option maxHeartbeats 1300000 in
theorem Side.gramB {t : ℝ} (s : Side A B (h t)) :
    0 ≤ gramB (delta (portrait A B) t) := by
  have g := s.weighted_mix (A*B*B-B*B*A) (B*A*A-A*A*B)
  simp only [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,
    Complex.sub_re,conjTranspose_mul,s.a.eq,s.b.eq,
    ← Matrix.mul_assoc] at g
  simp only [rotate_baaaaab (A := A) (B := B),rotate_aababaa (A := A) (B := B),
    rotate_baaabaa (A := A) (B := B),rotate_aabaaab (A := A) (B := B),
    rotate_bbaaabb (A := A) (B := B),rotate_abbbbaa (A := A) (B := B),
    rotate_aabbbba (A := A) (B := B),rotate_baababb (A := A) (B := B),
    rotate_abbbaab (A := A) (B := B),rotate_bbaabba (A := A) (B := B),
    rotate_abbaabb (A := A) (B := B),rotate_bbabbaa (A := A) (B := B),
    rotate_abbabba (A := A) (B := B),rotate_baabbba (A := A) (B := B),
    rotate_bbabaab (A := A) (B := B),reverse_pair s.a s.b,
    Complex.star_def,Complex.conj_re] at g
  simp only [Seven.gramB,delta,portrait,sA,sB,sC,sD,sF]
  linarith


end FormalResearch.Quantum.Renyi.Lower.Seven

