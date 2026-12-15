import FormalResearch.Quantum.SevenGramMix

/-!
# Two moving tangent rows

Each row used below is a nonnegative weighted quadratic form.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}



set_option maxHeartbeats 1300000 in
theorem Side.bend₀ {t : ℝ} (s : Side A B (h t)) :
    0 ≤ bend₀ (delta (portrait A B) t) t := by
  have g := (weighted_gram s.psd (A*B*B+B*A*B+B*B*A-(3*t:ℝ) • (A*A*A))).1
  have n := s.norm
  simp only [pow_succ,pow_zero,Matrix.one_mul] at n
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,
    Complex.add_re,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,
    smul_eq_mul,conjTranspose_mul,s.a.eq,s.b.eq,
    ← Matrix.mul_assoc] at g
  simp only [rotate_bbaaaaa (A := A) (B := B),rotate_abbaaaa (A := A) (B := B),
    rotate_aaaabba (A := A) (B := B),rotate_babaaaa (A := A) (B := B),
    rotate_bbaaabb (A := A) (B := B),rotate_bbaabab (A := A) (B := B),
    rotate_bbaabba (A := A) (B := B),rotate_abbaabb (A := A) (B := B),
    rotate_abbabba (A := A) (B := B),rotate_bababab (A := A) (B := B),
    rotate_abbabab (A := A) (B := B),rotate_bababba (A := A) (B := B),
    rotate_babaabb (A := A) (B := B),reverse_pair s.a s.b,
    Complex.star_def,Complex.conj_re,
    n] at g
  have p := s.price
  simp only [h,seven,sA,sB,sC,sD,sE,sF,sG,sH] at p
  simp only [Seven.bend₀,delta,portrait,sA,sB,sC,sD,sE,sF,sG,sH]
  linarith

set_option maxHeartbeats 1300000 in
theorem Side.bend₁ {t : ℝ} (s : Side A B (h t)) :
    0 ≤ bend₁ (delta (portrait A B) t) t := by
  have g := (weighted_gram s.psd (A*B*B+B*A*B-B*B*A-(t:ℝ) • (A*A*A))).1
  have n := s.norm
  simp only [pow_succ,pow_zero,Matrix.one_mul] at n
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,
    Complex.add_re,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,
    smul_eq_mul,conjTranspose_mul,s.a.eq,s.b.eq,
    ← Matrix.mul_assoc] at g
  simp only [rotate_bbaaaaa (A := A) (B := B),rotate_abbaaaa (A := A) (B := B),
    rotate_aaaabba (A := A) (B := B),rotate_babaaaa (A := A) (B := B),
    rotate_bbaaabb (A := A) (B := B),rotate_bbaabab (A := A) (B := B),
    rotate_bbaabba (A := A) (B := B),rotate_abbaabb (A := A) (B := B),
    rotate_abbabba (A := A) (B := B),rotate_bababab (A := A) (B := B),
    rotate_abbabab (A := A) (B := B),rotate_bababba (A := A) (B := B),
    rotate_babaabb (A := A) (B := B),reverse_pair s.a s.b,
    Complex.star_def,Complex.conj_re,
    n] at g
  have p := s.price
  simp only [h,seven,sA,sB,sC,sD,sE,sF,sG,sH] at p
  simp only [Seven.bend₁,delta,portrait,sA,sB,sC,sD,sE,sF,sG,sH]
  linarith


end FormalResearch.Quantum.Renyi.Lower.Seven

