import FormalResearch.Quantum.PetzMaximum

/-!
# Upper equality using only the two actual Petz root pairs

Normalize the two roots together. The scalar prices and both matrix
tests then live entirely on the given Petz inputs.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {u : ℝ}

def first (m : ℕ) (P Q : Sq ι) := weight m (cost m P Q) • root m P
def second (m : ℕ) (P Q : Sq ι) := weight m (cost m P Q) • root m Q

def Shape (m : ℕ) (r : ℝ) (P Q : Sq ι) :=
  Balanced (first m P Q+second m P Q) (first m P Q-second m P Q) r

def DoubleShape (m : ℕ) (r : ℝ) (P Q : Sq ι) :=
  let X := (2:ℝ) • first m P Q
  let Y := (2:ℝ) • second m P Q
  Balanced (cq X Y) (off (CFC.sqrt X) (CFC.sqrt Y)) r

theorem Match.first (s : Match m P Q A B u) (hm : 0 < m) :
    sandwich m (A+B) A = Petz.first m P Q := by rw [Petz.first,s.weight hm,s.zero]

theorem Match.second (s : Match m P Q A B u) (hm : 0 < m) :
    sandwich m (A+B) B = Petz.second m P Q := by rw [Petz.second,s.weight hm,s.one]

theorem Match.inverse_cost (s : Match m P Q A B u) (hm : 0 < m) :
    k m (cq A B) = 1/Petz.cost m P Q := by
  rw [← cost_eq m s.petz.left s.petz.right,s.up_cost hm,s.down_cost hm,one_div,one_div,inv_inv]

theorem Match.tests_four (s : Match 4 P Q A B u) :
    (ClassicalShape A B ↔ Shape 4 (pick (8*(1/cost 4 P Q))) P Q) ∧
    (DualShape A B ↔ DoubleShape 4 (pick (cost 4 P Q)) P Q) := by
  have n : 0 < (4:ℕ) := by decide
  have k := cost_pos n s.petz.left s.petz.right s.petz.norm
  have e : (8:ℝ)/(8*(1/cost 4 P Q)) = cost 4 P Q := by field_simp
  constructor
  · rw [ClassicalShape,← original_balanced s.down.left s.down.right,
      price,s.inverse_cost n,← sum_sandwich,← sand_sub,s.first n,s.second n,Shape]
  · dsimp only [DualShape,DoubleShape]
    rw [(combined 4 A B).1,(combined 4 A B).2,s.first n,s.second n,price,s.inverse_cost n,e]

theorem Match.tests_five (s : Match 5 P Q A B u) :
    (Five.ClassicalShape A B ↔ Shape 5 (Five.pick (16*(1/cost 5 P Q))) P Q) ∧
    (Five.DualShape A B ↔ DoubleShape 5 (Five.pick (cost 5 P Q)) P Q) := by
  have n : 0 < (5:ℕ) := by decide
  have k := cost_pos n s.petz.left s.petz.right s.petz.norm
  have e : (16:ℝ)/(16*(1/cost 5 P Q)) = cost 5 P Q := by field_simp
  constructor
  · rw [Five.ClassicalShape,← Five.original_balanced s.down.left s.down.right,
      Five.price,s.inverse_cost n,← sum_sandwich,← sand_sub,s.first n,s.second n,Shape]
  · dsimp only [Five.DualShape,DoubleShape]
    rw [(combined 5 A B).1,(combined 5 A B).2,s.first n,s.second n,Five.price,s.inverse_cost n,e]


end FormalResearch.Quantum.Renyi.Petz
