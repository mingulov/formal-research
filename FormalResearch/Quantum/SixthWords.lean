import FormalResearch.Quantum.FifthBEC

/-!
# The seven even nonconstant necklaces at order six

Capital letters in the names record cyclic trace coordinates,
not powers of scalar means. In particular there are three distinct
two-B words, three four-B words and the single six-B word.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

def sixU (A B : Sq ι) := (A*A*A*A*B*B).trace.re
def sixV (A B : Sq ι) := (A*A*A*B*A*B).trace.re
def sixW (A B : Sq ι) := (A*A*B*A*A*B).trace.re
def sixX (A B : Sq ι) := (A*A*B*B*B*B).trace.re
def sixY (A B : Sq ι) := (A*B*A*B*B*B).trace.re
def sixZ (A B : Sq ι) := (A*B*B*A*B*B).trace.re
def sixQ (_A B : Sq ι) := (B*B*B*B*B*B).trace.re

def six (A B : Sq ι) :=
  6*sixU A B + 6*sixV A B + 3*sixW A B +
  6*sixX A B + 6*sixY A B + 3*sixZ A B + sixQ A B

theorem cycle_six (A B C D E F : Sq ι) :
    (A*B*C*D*E*F).trace = (F*A*B*C*D*E).trace := by
  rw [trace_mul_cycle,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem rotate_baaaab :
    (B*A*A*A*A*B).trace = (A*A*A*A*B*B).trace :=
  (cycle_six A A A A B B).symm

theorem rotate_bbaaaa :
    (B*B*A*A*A*A).trace = (A*A*A*A*B*B).trace :=
  (cycle_six B A A A A B).symm.trans rotate_baaaab

theorem rotate_abbaaa :
    (A*B*B*A*A*A).trace = (A*A*A*A*B*B).trace :=
  (cycle_six B B A A A A).symm.trans rotate_bbaaaa

theorem rotate_aabbaa :
    (A*A*B*B*A*A).trace = (A*A*A*A*B*B).trace :=
  (cycle_six A B B A A A).symm.trans rotate_abbaaa

theorem rotate_aaabba :
    (A*A*A*B*B*A).trace = (A*A*A*A*B*B).trace :=
  (cycle_six A A B B A A).symm.trans rotate_aabbaa

theorem rotate_baaaba :
    (B*A*A*A*B*A).trace = (A*A*A*B*A*B).trace :=
  (cycle_six A A A B A B).symm

theorem rotate_abaaab :
    (A*B*A*A*A*B).trace = (A*A*A*B*A*B).trace :=
  (cycle_six B A A A B A).symm.trans rotate_baaaba

theorem rotate_babaaa :
    (B*A*B*A*A*A).trace = (A*A*A*B*A*B).trace :=
  (cycle_six A B A A A B).symm.trans rotate_abaaab

theorem rotate_ababaa :
    (A*B*A*B*A*A).trace = (A*A*A*B*A*B).trace :=
  (cycle_six B A B A A A).symm.trans rotate_babaaa

theorem rotate_aababa :
    (A*A*B*A*B*A).trace = (A*A*A*B*A*B).trace :=
  (cycle_six A B A B A A).symm.trans rotate_ababaa

theorem rotate_baabaa :
    (B*A*A*B*A*A).trace = (A*A*B*A*A*B).trace :=
  (cycle_six A A B A A B).symm

theorem rotate_abaaba :
    (A*B*A*A*B*A).trace = (A*A*B*A*A*B).trace :=
  (cycle_six B A A B A A).symm.trans rotate_baabaa

theorem rotate_baabbb :
    (B*A*A*B*B*B).trace = (A*A*B*B*B*B).trace :=
  (cycle_six A A B B B B).symm

theorem rotate_bbaabb :
    (B*B*A*A*B*B).trace = (A*A*B*B*B*B).trace :=
  (cycle_six B A A B B B).symm.trans rotate_baabbb

theorem rotate_bbbaab :
    (B*B*B*A*A*B).trace = (A*A*B*B*B*B).trace :=
  (cycle_six B B A A B B).symm.trans rotate_bbaabb

theorem rotate_bbbbaa :
    (B*B*B*B*A*A).trace = (A*A*B*B*B*B).trace :=
  (cycle_six B B B A A B).symm.trans rotate_bbbaab

theorem rotate_abbbba :
    (A*B*B*B*B*A).trace = (A*A*B*B*B*B).trace :=
  (cycle_six B B B B A A).symm.trans rotate_bbbbaa

theorem rotate_bababb :
    (B*A*B*A*B*B).trace = (A*B*A*B*B*B).trace :=
  (cycle_six A B A B B B).symm

theorem rotate_bbabab :
    (B*B*A*B*A*B).trace = (A*B*A*B*B*B).trace :=
  (cycle_six B A B A B B).symm.trans rotate_bababb

theorem rotate_bbbaba :
    (B*B*B*A*B*A).trace = (A*B*A*B*B*B).trace :=
  (cycle_six B B A B A B).symm.trans rotate_bbabab

theorem rotate_abbbab :
    (A*B*B*B*A*B).trace = (A*B*A*B*B*B).trace :=
  (cycle_six B B B A B A).symm.trans rotate_bbbaba

theorem rotate_babbba :
    (B*A*B*B*B*A).trace = (A*B*A*B*B*B).trace :=
  (cycle_six A B B B A B).symm.trans rotate_abbbab

theorem rotate_babbab :
    (B*A*B*B*A*B).trace = (A*B*B*A*B*B).trace :=
  (cycle_six A B B A B B).symm

theorem rotate_bbabba :
    (B*B*A*B*B*A).trace = (A*B*B*A*B*B).trace :=
  (cycle_six B A B B A B).symm.trans rotate_babbab

end

end FormalResearch.Quantum.Renyi
