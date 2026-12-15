import FormalResearch.Quantum.PetzSixTests
import FormalResearch.Quantum.SixRigidity

/-!
# Every attaining reciprocal-order root pair

No normalization or commutation assumptions on the Petz inputs beyond the state hypotheses.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}

theorem hgt_V_17_six_iff (s : State P Q) (t : State R S) :
    let H := up 6 (cq P Q)
    let G := up 6 (cq R S)
    let J := up 6 (cnot P Q R S)
    let p := cost 6 P Q
    let q := cost 6 R S
    UpperExact Six.bin Six.inv Six.conv H G J ↔
      (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨
      (H+G ≤ log 2 ∧ Shape 6 (Six.pick (32*(1/p))) P Q ∧ Shape 6 (Six.pick (32*(1/q))) R S) ∨
      (log 2 ≤ H+G ∧ DoubleShape 6 (Six.pick p) P Q ∧ DoubleShape 6 (Six.pick q) R S) := by
  have n : 0 < (6:ℕ) := by decide
  have a := lifted_match n s
  have b := lifted_match n t
  have e := Six.full_rigidity a.down.left a.down.right a.down.norm b.down.left b.down.right b.down.norm
  dsimp only at e ⊢
  rw [← a.entropy_eq n,← b.entropy_eq n,a.tests_six.1,b.tests_six.1,
    a.tests_six.2,b.tests_six.2] at e
  rw [← e,Six.Hits,Six.pscBound]
  have z := a.chain b n
  constructor
  · intro j
    constructor
    · intro l; linarith [j.1 l]
    · intro l; linarith [j.2 l]
  · intro j
    constructor
    · intro l; linarith [j.1 l]
    · intro l; linarith [j.2 l]


end FormalResearch.Quantum.Renyi.Petz
