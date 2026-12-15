import FormalResearch.Quantum.PetzTests
import FormalResearch.Quantum.PetzSixFull

/-!
# Petz tests on the original root pairs

A common positive normalization cancels from the doubled shape.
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

theorem scale_pair {x : ℝ} (p : 0 < x) :
    Balanced (x • A) (x • B) r ↔ Balanced A B r := by
  have preserve : ∀ {U V : Sq ι} (a : ℝ), Balanced U V r → Balanced (a • U) (a • V) r := by
    intro U V a h
    refine ⟨(h.1.smul_left a).smul_right a,?_⟩
    rw [smul_pow,smul_pow,h.2,smul_comm]
  refine ⟨fun h => ?_,preserve x⟩
  simpa only [inv_smul_smul₀ p.ne'] using preserve x⁻¹ h

theorem Match.tests_six (s : Match 6 P Q A B u) :
    (Six.ClassicalShape A B ↔ Shape 6 (Six.pick (32*(1/cost 6 P Q))) P Q) ∧
    (Six.DualShape A B ↔ DoubleShape 6 (Six.pick (cost 6 P Q)) P Q) := by
  have n : 0 < (6:ℕ) := by decide
  have k := cost_pos n s.petz.left s.petz.right s.petz.norm
  have e : (32:ℝ)/(32*(1/cost 6 P Q)) = cost 6 P Q := by field_simp
  constructor
  · rw [Six.ClassicalShape,← Six.original_balanced s.down.left s.down.right,
      Six.price,s.inverse_cost n,← sum_sandwich,← sand_sub,s.first n,s.second n,Shape]
  · dsimp only [Six.DualShape,DoubleShape]
    rw [Six.dualA,Six.dualB,scale_pair (Six.scale_pos (Six.side s.down.left s.down.right s.down.norm).pos),
      Six.diagDual,Six.biasDual,(combined 6 A B).1,(combined 6 A B).2,s.first n,s.second n,Six.price,s.inverse_cost n,e]


end FormalResearch.Quantum.Renyi.Petz
