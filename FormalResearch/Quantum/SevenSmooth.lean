import FormalResearch.Quantum.SevenGramMix

/-!
# Two aggregate tangent tests

The two tests together force nonnegative price offsets. The
odd trace on its own need not have the same termwise signs.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def inEven (l : Offset) (t : ℝ) :=
  (3/5+2*t)*l.a - l.b/5 - 7*t*l.c/30 + t*l.d/10 - l.e/25 - l.g/5

def inOdd (l : Offset) (t : ℝ) :=
  -t*(6/5+t)*l.a + (1+2*t/5)*l.b + 17*t^2*l.c/300 - 3*t^2*l.d/100 -
    4*t*l.f/5 - 2*t*l.g/5

set_option maxHeartbeats 1300000 in
theorem Side.smoothEven {t : ℝ} (s : Side A B (h t)) :
    0 ≤ inEven (delta (portrait A B) t) t := by
  have g := (weighted_gram s.psd ((2:ℝ) • (A*B*B)+(3:ℝ) • (B*A*B)-(5*t:ℝ) • (A*A*A))).1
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
  simp only [inEven,delta,portrait,sA,sB,sC,sD,sE,sF,sG,sH]
  linarith

set_option maxHeartbeats 1300000 in
theorem Side.smoothOdd {t : ℝ} (s : Side A B (h t)) :
    0 ≤ inOdd (delta (portrait A B) t) t := by
  have g := (weighted_gram s.psd ((3*t:ℝ) • (A*A*B)+(2*t:ℝ) • (A*B*A)-(5:ℝ) • (B*B*B))).1
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,trace_add,
    Complex.add_re,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,Complex.smul_re,
    smul_eq_mul,conjTranspose_mul,s.a.eq,s.b.eq,
    ← Matrix.mul_assoc] at g
  simp only [rotate_baaaaab (A := A) (B := B),rotate_baaaaba (A := A) (B := B),
    rotate_abaaaab (A := A) (B := B),rotate_abaaaba (A := A) (B := B),
    rotate_baaabbb (A := A) (B := B),rotate_bbbaaab (A := A) (B := B),
    rotate_bbbaaba (A := A) (B := B),rotate_bbbabbb (A := A) (B := B),
    rotate_abaabbb (A := A) (B := B),reverse_pair s.a s.b,
    Complex.star_def,Complex.conj_re] at g
  have p := s.price
  simp only [h,seven,sA,sB,sC,sD,sE,sF,sG,sH] at p
  simp only [inOdd,delta,portrait,sA,sB,sC,sD,sE,sF,sG,sH]
  linarith [congrArg (fun x => t*x) p]


end FormalResearch.Quantum.Renyi.Lower.Seven

