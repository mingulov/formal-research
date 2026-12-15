import FormalResearch.Quantum.PetzSixShape

/-!
# Three exact Petz regions at α = 1/6

Fix the commuting class, the cubic class, or their union. In each
case arbitrary finite competitors and the small fair witnesses give
the identical scalar band. The class may be on either side.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def Model.achieved (k : Model) (H G J : ℝ) :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : DecidableEq ι) (_ : DecidableEq κ)
    (P Q : Sq ι) (R S : Sq κ), State P Q ∧ State R S ∧ (k.petz P Q ∨ k.petz R S) ∧
      up 6 (cq P Q) = H ∧ up 6 (cq R S) = G ∧ up 6 (cnot P Q R S) = J

variable {J : ℝ}

theorem range_six (s : State P Q) : 0 ≤ up 6 (cq P Q) ∧ up 6 (cq P Q) ≤ log 2 := by
  have n : 0 < (6:ℕ) := by decide
  have a := lifted_match n s
  rw [a.entropy_eq n]
  exact Six.input_range a.down.left a.down.right a.down.norm

theorem Model.necessary (k : Model) (h : k.achieved H G J) : k.band H G J := by
  obtain ⟨ι,κ,x,y,e,f,P,Q,R,S,s,t,g,rfl,rfl,rfl⟩ := h
  have n : 0 < (6:ℕ) := by decide
  exact ⟨range_six s,range_six t,hgt_V_17_bec s t (by decide) (by decide),
    k.upper (lifted_match n s) (lifted_match n t) g⟩

theorem Model.enlarge (k : Model) (h : k.small H G J) : k.achieved H G J := by
  obtain ⟨R,S,g,_,p,y,P,Q,f,_,x,z⟩ := h
  exact ⟨FlagQubit,Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,
    P,Q,R,S,f.1,g.1,Or.inr p,x,y,z⟩

theorem petz_six_region (k : Model) : k.achieved H G J ↔ k.band H G J :=
  ⟨k.necessary,fun h => k.enlarge (Model.fill h)⟩

theorem petz_six_small (k : Model) : k.small H G J ↔ k.band H G J :=
  ⟨fun h => k.necessary (k.enlarge h),Model.fill⟩

theorem petz_six_compression (k : Model) : k.achieved H G J ↔ k.small H G J :=
  (petz_six_region k).trans (petz_six_small k).symm

end FormalResearch.Quantum.Renyi.Petz
