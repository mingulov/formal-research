import FormalResearch.Quantum.PetzSixTests
import FormalResearch.Quantum.SevenRigidity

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


variable {u : ℝ}

theorem Match.tests_seven (s : Match 7 P Q A B u) :
    (Seven.ClassicalShape A B ↔ Shape 7 (Seven.pick (64*(1/cost 7 P Q))) P Q) ∧
    (Seven.DualShape A B ↔ DoubleShape 7 (Seven.pick (cost 7 P Q)) P Q) := by
  have n : 0 < (7:ℕ) := by decide
  have k := cost_pos n s.petz.left s.petz.right s.petz.norm
  have e : (64:ℝ)/(64*(1/cost 7 P Q)) = cost 7 P Q := by field_simp
  constructor
  · rw [Seven.ClassicalShape,← Seven.original_balanced s.down.left s.down.right,
      Seven.price,s.inverse_cost n,← sum_sandwich,← sand_sub,s.first n,s.second n,Shape]
  · dsimp only [Seven.DualShape,DoubleShape]
    rw [Seven.dualA,Seven.dualB,scale_pair (Seven.scale_pos (Seven.side s.down.left s.down.right s.down.norm).pos),
      Six.diagDual,Six.biasDual,(combined 7 A B).1,(combined 7 A B).2,s.first n,s.second n,Seven.price,s.inverse_cost n,e]


theorem hgt_V_17_seven_iff (s : State P Q) (t : State R S) :
    let H := up 7 (cq P Q)
    let G := up 7 (cq R S)
    let J := up 7 (cnot P Q R S)
    let p := cost 7 P Q
    let q := cost 7 R S
    UpperExact Seven.bin Seven.inv Seven.conv H G J ↔
      (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨
      (H+G ≤ log 2 ∧ Shape 7 (Seven.pick (64*(1/p))) P Q ∧ Shape 7 (Seven.pick (64*(1/q))) R S) ∨
      (log 2 ≤ H+G ∧ DoubleShape 7 (Seven.pick p) P Q ∧ DoubleShape 7 (Seven.pick q) R S) := by
  have n : 0 < (7:ℕ) := by decide
  have a := lifted_match n s
  have b := lifted_match n t
  have e := Seven.full_rigidity a.down.left a.down.right a.down.norm b.down.left b.down.right b.down.norm
  dsimp only at e ⊢
  rw [← a.entropy_eq n,← b.entropy_eq n,a.tests_seven.1,b.tests_seven.1,
    a.tests_seven.2,b.tests_seven.2] at e
  rw [← e,Seven.Hits,Seven.pscBound]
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
