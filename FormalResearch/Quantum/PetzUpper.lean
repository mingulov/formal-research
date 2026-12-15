import FormalResearch.Quantum.PetzInverse
import FormalResearch.Quantum.LowerHGT
import FormalResearch.Quantum.LowerFiveHGT

/-!
# The two upper branches on (V.17)

The entropies being bounded have order 1/m. The ordinary binary
entropy in the two formulae still has order m, not order 1/m.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {u v : ℝ} {C D : Sq κ}

def Upper (b i : ℝ → ℝ) (conv : ℝ → ℝ → ℝ) (H G J : ℝ) :=
  (H+G ≤ log 2 → J ≤ H+G-b (conv (i H) (i G))) ∧
  (log 2 ≤ H+G → J ≤ log 2-b (conv (i (log 2-H)) (i (log 2-G))))

theorem Match.upper_four (s : Match 4 P Q A B u) (t : Match 4 R S C D v) :
    Upper Lower.bin Lower.inv Lower.conv (up 4 (cq P Q)) (up 4 (cq R S))
      (up 4 (cnot P Q R S)) := by
  obtain ⟨a,b⟩ := Lower.arbitrary_priors s.down.left s.down.right s.down.norm
    t.down.left t.down.right t.down.norm
  have n : 0 < (4:ℕ) := by decide
  have h := s.chain t n
  rw [s.entropy_eq n,t.entropy_eq n] at h ⊢
  constructor
  · intro j
    linarith [a j]
  · intro j
    linarith [b j]

theorem hgt_V_17_four (s : State P Q) (t : State R S) :
    let H := up 4 (cq P Q)
    let G := up 4 (cq R S)
    let J := up 4 (cnot P Q R S)
    let b := Lower.bin
    let i := Lower.inv
    let c := Lower.conv
    (H+G ≤ log 2 → J ≤ H+G-b (c (i H) (i G))) ∧
    (log 2 ≤ H+G → J ≤ log 2-b (c (i (log 2-H)) (i (log 2-G)))) := by
  have n : 0 < (4:ℕ) := by decide
  exact (lifted_match n s).upper_four (lifted_match n t)

theorem Match.upper_five (s : Match 5 P Q A B u) (t : Match 5 R S C D v) :
    Upper Lower.Five.bin Lower.Five.inv Lower.Five.conv (up 5 (cq P Q)) (up 5 (cq R S))
      (up 5 (cnot P Q R S)) := by
  obtain ⟨a,b⟩ := Lower.Five.arbitrary_priors s.down.left s.down.right s.down.norm
    t.down.left t.down.right t.down.norm
  have n : 0 < (5:ℕ) := by decide
  have h := s.chain t n
  rw [s.entropy_eq n,t.entropy_eq n] at h ⊢
  constructor
  · intro j
    linarith [a j]
  · intro j
    linarith [b j]

theorem hgt_V_17_five (s : State P Q) (t : State R S) :
    let H := up 5 (cq P Q)
    let G := up 5 (cq R S)
    let J := up 5 (cnot P Q R S)
    let b := Lower.Five.bin
    let i := Lower.Five.inv
    let c := Lower.Five.conv
    (H+G ≤ log 2 → J ≤ H+G-b (c (i H) (i G))) ∧
    (log 2 ≤ H+G → J ≤ log 2-b (c (i (log 2-H)) (i (log 2-G)))) := by
  have n : 0 < (5:ℕ) := by decide
  exact (lifted_match n s).upper_five (lifted_match n t)


end FormalResearch.Quantum.Renyi.Petz
