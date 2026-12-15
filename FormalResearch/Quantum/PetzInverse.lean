import FormalResearch.Quantum.PetzForward

/-!
# Two-sided invertibility on subnormalized CQ pairs

Both transforms preserve the entire state space and are inverse. This
statement intentionally does not assume equality of the two priors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {u : ℝ}

theorem Match.weight (s : Match m P Q A B u) (hm : 0 < m) :
    weight m (cost m P Q) = u := by
  have g := s.up_cost hm
  rw [cost_eq m s.petz.left s.petz.right] at g
  have c := cost_pos hm s.petz.left s.petz.right s.petz.norm
  have n := s.pos
  have e := weight_power c hm
  exact (pow_left_inj₀ (weight_pos c m).le n.le hm.ne').mp (by simpa only [g,one_div,inv_inv] using e)

theorem total_shift (s : State A B) (hm : 0 < m) :
    value (shift m) (total m A B) = value (-exponent m) (A+B) := by
  have e : (total m A B)^m = A+B := sandwich_scale (s.left.add s.right) hm
  have n := sandwich_psd m (A+B) (s.left.add s.right)
  have g := value_power n m (-exponent m)
  change value (-exponent m) ((total m A B)^m) = value ((m:ℝ)* -exponent m) (total m A B) at g
  rw [e,show (m:ℝ)* -exponent m = shift m by unfold exponent shift; field_simp; ring] at g
  exact g.symm

theorem Match.left_inverse (s : Match m P Q A B u) (hm : 0 < m) :
    lifted m P Q = (A,B) := by
  have e : A+B-B = A := add_sub_cancel_right _ _
  have f : A+B-A = B := add_sub_cancel_left _ _
  rw [lifted,s.weight hm,← s.zero,← s.one,sum_sandwich,liftBlock,liftBlock,
    total_shift s.down hm,sandwich,sandwich,
    undo (s.down.left.add s.down.right) s.down.left.isHermitian
      ((s.down.left.add s.down.right).add s.down.left) (by rw [f]; exact s.down.right),
    undo (s.down.left.add s.down.right) s.down.right.isHermitian
      ((s.down.left.add s.down.right).add s.down.right) (by rw [e]; exact s.down.left)]

theorem lifted_surjective (s : State A B) (hm : 0 < m) :
    lifted m (tilted m A B).1 (tilted m A B).2 = (A,B) :=
  (tilted_match s hm).left_inverse hm


end FormalResearch.Quantum.Renyi.Petz
