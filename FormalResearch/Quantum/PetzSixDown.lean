import FormalResearch.Quantum.PetzSixRange

/-!
# Three exact sandwiched regions at order six

The comparison classes map in both directions. The restriction need
only hold on one side and can always be placed on the qubit side of
a small witness, even if the competitor had it on the other side.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def Model.down (k : Model) (H G Z : ℝ) :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : DecidableEq ι) (_ : DecidableEq κ)
    (P Q : Sq ι) (R S : Sq κ), State P Q ∧ State R S ∧ (k.sandwiched P Q ∨ k.sandwiched R S) ∧
      entropy 6 (cq P Q) = H ∧ entropy 6 (cq R S) = G ∧ output 6 P Q R S = Z

def Model.downSmall (k : Model) (H G Z : ℝ) :=
  ∃ (P Q : Sq FlagQubit) (R S : Sq (Fin 2)), FairBit P Q ∧ Swaps P Q ∧
    FairBit R S ∧ Swaps R S ∧ k.sandwiched R S ∧ entropy 6 (cq P Q) = H ∧
    entropy 6 (cq R S) = G ∧ output 6 P Q R S = Z

variable {Z : ℝ}

theorem Model.down_necessary (k : Model) (h : k.down H G Z) : k.band H G (H+G-Z) := by
  obtain ⟨ι,κ,x,y,e,f,P,Q,R,S,s,t,g,rfl,rfl,rfl⟩ := h
  have n : 0 < (6:ℕ) := by decide
  have a := tilted_match s n
  have b := tilted_match t n
  have c := ((a.comparison k).or (b.comparison k)).mp g
  exact k.necessary ⟨ι,κ,x,y,e,f,_,_,_,_,a.petz,b.petz,c,
    a.entropy_eq n,b.entropy_eq n,a.cnot_output b n⟩

theorem Model.down_fill (k : Model) (h : k.band H G (H+G-Z)) : k.downSmall H G Z := by
  obtain ⟨R,S,g,j,r,rfl,P,Q,f,i,rfl,z⟩ := Model.fill h
  have n : 0 < (6:ℕ) := by decide
  have a := lifted_match n f.1
  have b := lifted_match n g.1
  have p := i.lifted f.1 6
  have q := j.lifted g.1 6
  refine ⟨_,_,_,_,p.fair a.down,p,q.fair b.down,q,(b.comparison k).mpr r,
    (a.entropy_eq n).symm,(b.entropy_eq n).symm,?_⟩
  rw [a.parity b n,z,sub_sub_cancel]

theorem Model.down_enlarge (k : Model) (h : k.downSmall H G Z) : k.down H G Z := by
  obtain ⟨P,Q,R,S,f,_,g,_,r,x,y,z⟩ := h
  exact ⟨FlagQubit,Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,
    P,Q,R,S,f.1,g.1,Or.inr r,x,y,z⟩

theorem sandwiched_six_region (k : Model) : k.down H G Z ↔ k.band H G (H+G-Z) :=
  ⟨k.down_necessary,fun h => k.down_enlarge (k.down_fill h)⟩

theorem sandwiched_six_small (k : Model) : k.downSmall H G Z ↔ k.band H G (H+G-Z) :=
  ⟨fun h => k.down_necessary (k.down_enlarge h),k.down_fill⟩

theorem sandwiched_six_compression (k : Model) : k.down H G Z ↔ k.downSmall H G Z :=
  (sandwiched_six_region k).trans (sandwiched_six_small k).symm

theorem sandwiched_six_union :
    Model.either.down H G Z ↔ DownBand 6 Six.bin Six.inv H G Z :=
  (sandwiched_six_region _).trans band_duality

end FormalResearch.Quantum.Renyi.Petz
