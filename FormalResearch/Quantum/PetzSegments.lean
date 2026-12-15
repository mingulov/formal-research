import FormalResearch.Quantum.PetzScalar

/-!
# One qutrit and one qubit fill the endpoint segments

At every integer denominator above one, each model sweeps the entire
segment from the erasure value to its own endpoint. Neither endpoint
is presumed maximal here. The qubit stays fixed during the sweep.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


abbrev FlagQubit := Fin 2 ⊕ Fin 1

def WithPartner (m : ℕ) (R S : Sq κ) (H J : ℝ) :=
  ∃ P Q : Sq FlagQubit, FairBit P Q ∧ Swaps P Q ∧
    up m (cq P Q) = H ∧ up m (cnot P Q R S) = J

def Small (m : ℕ) (H G J : ℝ) :=
  ∃ R S : Sq (Fin 2), FairBit R S ∧ Swaps R S ∧ up m (cq R S) = G ∧ WithPartner m R S H J

variable {J : ℝ}

theorem symmetric_segment (hm : 1 < m)
    (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2)
    (p : ordinary m r = H) (q : ordinary m s = G)
    (l : floorH m H G ≤ J) (u : J ≤ H+G-ordinary m (conv r s)) :
    WithPartner m (sym₀ m s) (sym₁ m s) H J := by
  have n : 0 < m := by omega
  have x := (symmetric_entropy a b n).trans p
  have y := (symmetric_entropy c d n).trans q
  have z := symmetric_output n a b c d
  rw [p,q] at z
  rw [← x,← y] at l
  rw [← z] at u
  rw [← x]
  exact (sym_path (by omega : 1 < m) a b c d).fill (sym_fair c d m).1 hm l u

theorem phase_segment (hm : 1 < m)
    (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2)
    (p : log 2 - ordinary m r = H) (q : log 2 - ordinary m s = G)
    (l : floorH m H G ≤ J) (u : J ≤ log 2-ordinary m (conv r s)) :
    WithPartner m (phase₀ s) (phase₁ s) H J := by
  have n : 1 < m := by omega
  have x := (phase_entropy a b n).trans p
  have y := (phase_entropy c d n).trans q
  rw [← x,← y] at l
  rw [← phase_output n a b c d] at u
  rw [← x]
  have z := (phase_path n a b c d).fill (J := J) (phase_bit c d).1 hm
  rw [sub_sub_cancel] at z
  exact z l u

end FormalResearch.Quantum.Renyi.Petz
