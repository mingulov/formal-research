import FormalResearch.Quantum.PetzTests

/-!
# Necessary and sufficient conditions for both upper bounds

At the seam take the union of the two shape classes. An endpoint
on either input makes both numerator comparisons exact automatically.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

theorem hgt_V_17_four_iff (s : State P Q) (t : State R S) :
    let H := up 4 (cq P Q)
    let G := up 4 (cq R S)
    let J := up 4 (cnot P Q R S)
    let p := cost 4 P Q
    let q := cost 4 R S
    UpperExact bin inv conv H G J ↔
      (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨
      (H+G ≤ log 2 ∧ Shape 4 (pick (8*(1/p))) P Q ∧ Shape 4 (pick (8*(1/q))) R S) ∨
      (log 2 ≤ H+G ∧ DoubleShape 4 (pick p) P Q ∧ DoubleShape 4 (pick q) R S) := by
  have n : 0 < (4:ℕ) := by decide
  have a := lifted_match n s
  have b := lifted_match n t
  have e := matrix_rigidity a.down.left a.down.right a.down.norm b.down.left b.down.right b.down.norm
  dsimp only at e ⊢
  rw [← a.entropy_eq n,← b.entropy_eq n,a.tests_four.1,b.tests_four.1,
    a.tests_four.2,b.tests_four.2] at e
  rw [← e]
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

theorem hgt_V_17_five_iff (s : State P Q) (t : State R S) :
    let H := up 5 (cq P Q)
    let G := up 5 (cq R S)
    let J := up 5 (cnot P Q R S)
    let p := cost 5 P Q
    let q := cost 5 R S
    UpperExact Five.bin Five.inv Five.conv H G J ↔
      (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨
      (H+G ≤ log 2 ∧ Shape 5 (Five.pick (16*(1/p))) P Q ∧ Shape 5 (Five.pick (16*(1/q))) R S) ∨
      (log 2 ≤ H+G ∧ DoubleShape 5 (Five.pick p) P Q ∧ DoubleShape 5 (Five.pick q) R S) := by
  have n : 0 < (5:ℕ) := by decide
  have a := lifted_match n s
  have b := lifted_match n t
  have e := Five.matrix_rigidity a.down.left a.down.right a.down.norm b.down.left b.down.right b.down.norm
  dsimp only at e ⊢
  rw [← a.entropy_eq n,← b.entropy_eq n,a.tests_five.1,b.tests_five.1,
    a.tests_five.2,b.tests_five.2] at e
  rw [← e]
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
