import FormalResearch.Quantum.SixthBEC

/-!
# Seventh-order trace necklaces and chirality

For the first time, reversing a trace word need not be a cyclic
shift. Keep both AABABBB and AABBBAB until the adjoint is used.
Their common real part and opposite imaginary parts both matter.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

def sA (A B : Sq ι) := (A*A*A*A*A*B*B).trace.re
def sB (A B : Sq ι) := (A*A*A*A*B*A*B).trace.re
def sC (A B : Sq ι) := (A*A*A*B*A*A*B).trace.re
def sD (A B : Sq ι) := (A*A*A*B*B*B*B).trace.re
def sE (A B : Sq ι) := (A*A*B*A*B*B*B).trace.re
def sF (A B : Sq ι) := (A*A*B*B*A*B*B).trace.re
def sG (A B : Sq ι) := (A*B*A*B*A*B*B).trace.re
def sH (A B : Sq ι) := (A*B*B*B*B*B*B).trace.re
def sI (A B : Sq ι) := (A*A*B*A*B*B*B).trace.im
def sR (A B : Sq ι) := (A*A*B*B*B*A*B).trace.re

def seven (A B : Sq ι) := sA A B + sB A B + sC A B + sD A B + 2*sE A B +
  sF A B + sG A B + sH A B

theorem cycle_seven (A B C D E F G : Sq ι) :
    (A*B*C*D*E*F*G).trace = (G*A*B*C*D*E*F).trace := by
  rw [trace_mul_cycle,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc]

theorem rotate_baaaaab :
    (B*A*A*A*A*A*B).trace = (A*A*A*A*A*B*B).trace :=
  (cycle_seven A A A A A B B).symm

theorem rotate_bbaaaaa :
    (B*B*A*A*A*A*A).trace = (A*A*A*A*A*B*B).trace :=
  (cycle_seven B A A A A A B).symm.trans rotate_baaaaab

theorem rotate_abbaaaa :
    (A*B*B*A*A*A*A).trace = (A*A*A*A*A*B*B).trace :=
  (cycle_seven B B A A A A A).symm.trans rotate_bbaaaaa

theorem rotate_aabbaaa :
    (A*A*B*B*A*A*A).trace = (A*A*A*A*A*B*B).trace :=
  (cycle_seven A B B A A A A).symm.trans rotate_abbaaaa

theorem rotate_aaabbaa :
    (A*A*A*B*B*A*A).trace = (A*A*A*A*A*B*B).trace :=
  (cycle_seven A A B B A A A).symm.trans rotate_aabbaaa

theorem rotate_aaaabba :
    (A*A*A*A*B*B*A).trace = (A*A*A*A*A*B*B).trace :=
  (cycle_seven A A A B B A A).symm.trans rotate_aaabbaa

theorem rotate_baaaaba :
    (B*A*A*A*A*B*A).trace = (A*A*A*A*B*A*B).trace :=
  (cycle_seven A A A A B A B).symm

theorem rotate_abaaaab :
    (A*B*A*A*A*A*B).trace = (A*A*A*A*B*A*B).trace :=
  (cycle_seven B A A A A B A).symm.trans rotate_baaaaba

theorem rotate_babaaaa :
    (B*A*B*A*A*A*A).trace = (A*A*A*A*B*A*B).trace :=
  (cycle_seven A B A A A A B).symm.trans rotate_abaaaab

theorem rotate_ababaaa :
    (A*B*A*B*A*A*A).trace = (A*A*A*A*B*A*B).trace :=
  (cycle_seven B A B A A A A).symm.trans rotate_babaaaa

theorem rotate_aababaa :
    (A*A*B*A*B*A*A).trace = (A*A*A*A*B*A*B).trace :=
  (cycle_seven A B A B A A A).symm.trans rotate_ababaaa

theorem rotate_aaababa :
    (A*A*A*B*A*B*A).trace = (A*A*A*A*B*A*B).trace :=
  (cycle_seven A A B A B A A).symm.trans rotate_aababaa

theorem rotate_baaabaa :
    (B*A*A*A*B*A*A).trace = (A*A*A*B*A*A*B).trace :=
  (cycle_seven A A A B A A B).symm

theorem rotate_abaaaba :
    (A*B*A*A*A*B*A).trace = (A*A*A*B*A*A*B).trace :=
  (cycle_seven B A A A B A A).symm.trans rotate_baaabaa

theorem rotate_aabaaab :
    (A*A*B*A*A*A*B).trace = (A*A*A*B*A*A*B).trace :=
  (cycle_seven A B A A A B A).symm.trans rotate_abaaaba

theorem rotate_baabaaa :
    (B*A*A*B*A*A*A).trace = (A*A*A*B*A*A*B).trace :=
  (cycle_seven A A B A A A B).symm.trans rotate_aabaaab

theorem rotate_abaabaa :
    (A*B*A*A*B*A*A).trace = (A*A*A*B*A*A*B).trace :=
  (cycle_seven B A A B A A A).symm.trans rotate_baabaaa

theorem rotate_aabaaba :
    (A*A*B*A*A*B*A).trace = (A*A*A*B*A*A*B).trace :=
  (cycle_seven A B A A B A A).symm.trans rotate_abaabaa

theorem rotate_baaabbb :
    (B*A*A*A*B*B*B).trace = (A*A*A*B*B*B*B).trace :=
  (cycle_seven A A A B B B B).symm

theorem rotate_bbaaabb :
    (B*B*A*A*A*B*B).trace = (A*A*A*B*B*B*B).trace :=
  (cycle_seven B A A A B B B).symm.trans rotate_baaabbb

theorem rotate_bbbaaab :
    (B*B*B*A*A*A*B).trace = (A*A*A*B*B*B*B).trace :=
  (cycle_seven B B A A A B B).symm.trans rotate_bbaaabb

theorem rotate_bbbbaaa :
    (B*B*B*B*A*A*A).trace = (A*A*A*B*B*B*B).trace :=
  (cycle_seven B B B A A A B).symm.trans rotate_bbbaaab

theorem rotate_abbbbaa :
    (A*B*B*B*B*A*A).trace = (A*A*A*B*B*B*B).trace :=
  (cycle_seven B B B B A A A).symm.trans rotate_bbbbaaa

theorem rotate_aabbbba :
    (A*A*B*B*B*B*A).trace = (A*A*A*B*B*B*B).trace :=
  (cycle_seven A B B B B A A).symm.trans rotate_abbbbaa

theorem rotate_baababb :
    (B*A*A*B*A*B*B).trace = (A*A*B*A*B*B*B).trace :=
  (cycle_seven A A B A B B B).symm

theorem rotate_bbaabab :
    (B*B*A*A*B*A*B).trace = (A*A*B*A*B*B*B).trace :=
  (cycle_seven B A A B A B B).symm.trans rotate_baababb

theorem rotate_bbbaaba :
    (B*B*B*A*A*B*A).trace = (A*A*B*A*B*B*B).trace :=
  (cycle_seven B B A A B A B).symm.trans rotate_bbaabab

theorem rotate_abbbaab :
    (A*B*B*B*A*A*B).trace = (A*A*B*A*B*B*B).trace :=
  (cycle_seven B B B A A B A).symm.trans rotate_bbbaaba

theorem rotate_babbbaa :
    (B*A*B*B*B*A*A).trace = (A*A*B*A*B*B*B).trace :=
  (cycle_seven A B B B A A B).symm.trans rotate_abbbaab

theorem rotate_ababbba :
    (A*B*A*B*B*B*A).trace = (A*A*B*A*B*B*B).trace :=
  (cycle_seven B A B B B A A).symm.trans rotate_babbbaa

theorem rotate_baabbab :
    (B*A*A*B*B*A*B).trace = (A*A*B*B*A*B*B).trace :=
  (cycle_seven A A B B A B B).symm

theorem rotate_bbaabba :
    (B*B*A*A*B*B*A).trace = (A*A*B*B*A*B*B).trace :=
  (cycle_seven B A A B B A B).symm.trans rotate_baabbab

theorem rotate_abbaabb :
    (A*B*B*A*A*B*B).trace = (A*A*B*B*A*B*B).trace :=
  (cycle_seven B B A A B B A).symm.trans rotate_bbaabba

theorem rotate_babbaab :
    (B*A*B*B*A*A*B).trace = (A*A*B*B*A*B*B).trace :=
  (cycle_seven A B B A A B B).symm.trans rotate_abbaabb

theorem rotate_bbabbaa :
    (B*B*A*B*B*A*A).trace = (A*A*B*B*A*B*B).trace :=
  (cycle_seven B A B B A A B).symm.trans rotate_babbaab

theorem rotate_abbabba :
    (A*B*B*A*B*B*A).trace = (A*A*B*B*A*B*B).trace :=
  (cycle_seven B B A B B A A).symm.trans rotate_bbabbaa

theorem rotate_bababab :
    (B*A*B*A*B*A*B).trace = (A*B*A*B*A*B*B).trace :=
  (cycle_seven A B A B A B B).symm

theorem rotate_bbababa :
    (B*B*A*B*A*B*A).trace = (A*B*A*B*A*B*B).trace :=
  (cycle_seven B A B A B A B).symm.trans rotate_bababab

theorem rotate_abbabab :
    (A*B*B*A*B*A*B).trace = (A*B*A*B*A*B*B).trace :=
  (cycle_seven B B A B A B A).symm.trans rotate_bbababa

theorem rotate_babbaba :
    (B*A*B*B*A*B*A).trace = (A*B*A*B*A*B*B).trace :=
  (cycle_seven A B B A B A B).symm.trans rotate_abbabab

theorem rotate_ababbab :
    (A*B*A*B*B*A*B).trace = (A*B*A*B*A*B*B).trace :=
  (cycle_seven B A B B A B A).symm.trans rotate_babbaba

theorem rotate_bababba :
    (B*A*B*A*B*B*A).trace = (A*B*A*B*A*B*B).trace :=
  (cycle_seven A B A B B A B).symm.trans rotate_ababbab

theorem rotate_babbbbb :
    (B*A*B*B*B*B*B).trace = (A*B*B*B*B*B*B).trace :=
  (cycle_seven A B B B B B B).symm

theorem rotate_bbabbbb :
    (B*B*A*B*B*B*B).trace = (A*B*B*B*B*B*B).trace :=
  (cycle_seven B A B B B B B).symm.trans rotate_babbbbb

theorem rotate_bbbabbb :
    (B*B*B*A*B*B*B).trace = (A*B*B*B*B*B*B).trace :=
  (cycle_seven B B A B B B B).symm.trans rotate_bbabbbb

theorem rotate_bbbbabb :
    (B*B*B*B*A*B*B).trace = (A*B*B*B*B*B*B).trace :=
  (cycle_seven B B B A B B B).symm.trans rotate_bbbabbb

theorem rotate_bbbbbab :
    (B*B*B*B*B*A*B).trace = (A*B*B*B*B*B*B).trace :=
  (cycle_seven B B B B A B B).symm.trans rotate_bbbbabb

theorem rotate_bbbbbba :
    (B*B*B*B*B*B*A).trace = (A*B*B*B*B*B*B).trace :=
  (cycle_seven B B B B B A B).symm.trans rotate_bbbbbab

theorem rotate_baabbba :
    (B*A*A*B*B*B*A).trace = (A*A*B*B*B*A*B).trace :=
  (cycle_seven A A B B B A B).symm

theorem rotate_abaabbb :
    (A*B*A*A*B*B*B).trace = (A*A*B*B*B*A*B).trace :=
  (cycle_seven B A A B B B A).symm.trans rotate_baabbba

theorem rotate_babaabb :
    (B*A*B*A*A*B*B).trace = (A*A*B*B*B*A*B).trace :=
  (cycle_seven A B A A B B B).symm.trans rotate_abaabbb

theorem rotate_bbabaab :
    (B*B*A*B*A*A*B).trace = (A*A*B*B*B*A*B).trace :=
  (cycle_seven B A B A A B B).symm.trans rotate_babaabb

theorem rotate_bbbabaa :
    (B*B*B*A*B*A*A).trace = (A*A*B*B*B*A*B).trace :=
  (cycle_seven B B A B A A B).symm.trans rotate_bbabaab

theorem rotate_abbbaba :
    (A*B*B*B*A*B*A).trace = (A*A*B*B*B*A*B).trace :=
  (cycle_seven B B B A B A A).symm.trans rotate_bbbabaa

end

end FormalResearch.Quantum.Renyi
