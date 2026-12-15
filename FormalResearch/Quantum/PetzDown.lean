import FormalResearch.Quantum.PetzRegion
import FormalResearch.Quantum.PetzLiftSwap

/-!
# Exact region duality, including the small fair witnesses

For all positive integer orders, attainable triples correspond under
J = H+G−Z. For fair witnesses keep the swapping symmetry explicit;
a fair prior alone would not justify transporting witnesses.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def output (m : ℕ) (P Q : Sq ι) (R S : Sq κ) :=
  entropy m (cq (xorZero P Q R S) (xorOne P Q R S))

def DownAchieved (m : ℕ) (H G Z : ℝ) :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : DecidableEq ι) (_ : DecidableEq κ)
    (P Q : Sq ι) (R S : Sq κ), State P Q ∧ State R S ∧ entropy m (cq P Q) = H ∧
      entropy m (cq R S) = G ∧ output m P Q R S = Z

def DownSmall (m : ℕ) (H G Z : ℝ) :=
  ∃ (P Q : Sq FlagQubit) (R S : Sq (Fin 2)), FairBit P Q ∧ Swaps P Q ∧
    FairBit R S ∧ Swaps R S ∧ entropy m (cq P Q) = H ∧ entropy m (cq R S) = G ∧
    output m P Q R S = Z

variable {Z : ℝ} {C D : Sq κ} {u v : ℝ}

theorem Match.cnot_output (s : Match m P Q A B u) (t : Match m R S C D v) (hm : 0 < m) :
    up m (cnot P Q R S) = entropy m (cq A B) + entropy m (cq C D) - output m A B C D := by
  have e := s.chain t hm
  rw [s.entropy_eq hm,t.entropy_eq hm] at e
  exact eq_sub_iff_add_eq.mpr e.symm

theorem Match.parity (s : Match m P Q A B u) (t : Match m R S C D v) (hm : 0 < m) :
    output m A B C D = up m (cq P Q) + up m (cq R S) - up m (cnot P Q R S) := by
  have e := s.chain t hm
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e.symm)

theorem attainable_duality (hm : 0 < m) :
    DownAchieved m H G Z ↔ Achieved m H G (H+G-Z) := by
  constructor
  · rintro ⟨ι,κ,x,y,e,f,P,Q,R,S,h,g,rfl,rfl,rfl⟩
    have a := tilted_match h hm
    have b := tilted_match g hm
    exact ⟨ι,κ,x,y,e,f,_,_,_,_,a.petz,b.petz,a.entropy_eq hm,b.entropy_eq hm,a.cnot_output b hm⟩
  · rintro ⟨ι,κ,x,y,e,f,P,Q,R,S,h,g,rfl,rfl,z⟩
    have a := lifted_match hm h
    have b := lifted_match hm g
    refine ⟨ι,κ,x,y,e,f,_,_,_,_,a.down,b.down,(a.entropy_eq hm).symm,(b.entropy_eq hm).symm,?_⟩
    rw [a.parity b hm,z,sub_sub_cancel]

theorem small_duality (hm : 0 < m) :
    DownSmall m H G Z ↔ Small m H G (H+G-Z) := by
  constructor
  · rintro ⟨P,Q,R,S,h,i,g,j,rfl,rfl,rfl⟩
    have a := tilted_match h.1 hm
    have b := tilted_match g.1 hm
    have p := i.transport m
    have q := j.transport m
    exact ⟨_,_,q.fair b.petz,q,b.entropy_eq hm,_,_,p.fair a.petz,p,a.entropy_eq hm,a.cnot_output b hm⟩
  · rintro ⟨R,S,g,j,rfl,P,Q,h,i,rfl,z⟩
    have a := lifted_match hm h.1
    have b := lifted_match hm g.1
    have p := i.lifted h.1 m
    have q := j.lifted g.1 m
    refine ⟨_,_,_,_,p.fair a.down,p,q.fair b.down,q,(a.entropy_eq hm).symm,
      (b.entropy_eq hm).symm,?_⟩
    rw [a.parity b hm,z,sub_sub_cancel]

end FormalResearch.Quantum.Renyi.Petz
