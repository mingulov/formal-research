import FormalResearch.Quantum.PetzSym

/-!
# Dimension optimality of the erasure lower bound

Exactly a qutrit and a qubit suffice for every prescribed entropy
pair. At an interior pair no smaller fair product dimension works.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {H G : ℝ}

theorem qubit_witness (hm : 1 < m) (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), FairBit P Q ∧ up m (cq P Q) = H := by
  obtain ⟨r,l,u,h⟩ := crossover hm a b
  exact ⟨_,_,sym_fair l u m,(symmetric_entropy l u (by omega : 0 < m)).trans h⟩

theorem hgt_V_17_small_minimum (lo : 4 ≤ m) (hi : m ≤ 7)
    (l : 0 ≤ H) (r : H ≤ log 2) (g : 0 ≤ G) (f : G ≤ log 2) :
    ∃ (P Q : Sq (Fin 3)) (R S : Sq (Fin 2)), FairBit P Q ∧ FairBit R S ∧
      up m (cq P Q) = H ∧ up m (cq R S) = G ∧ up m (cnot P Q R S) = floorH m H G ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), State A B → State C D →
        up m (cq A B) = H → up m (cq C D) = G →
        up m (cnot P Q R S) ≤ up m (cnot A B C D) := by
  obtain ⟨P,Q,a,x,p⟩ := erasure_model (by omega : 1 < m) l r
  obtain ⟨R,S,b,q⟩ := qubit_witness (by omega : 1 < m) g f
  have v := (hgt_V_17_bec_iff a.1 b.1 lo hi).mpr (Or.inl x)
  rw [p,q] at v
  refine ⟨P,Q,R,S,a,b,p,q,v,?_⟩
  intro ι κ _ _ _ _ A B C D s t k w
  rw [v,← k,← w]
  exact hgt_V_17_bec s t lo hi

theorem interior_product_bound (s : FairBit P Q) (t : FairBit R S)
    (lo : 4 ≤ m) (hi : m ≤ 7)
    (l : 0 < up m (cq P Q)) (r : up m (cq P Q) < log 2)
    (g : 0 < up m (cq R S)) (f : up m (cq R S) < log 2)
    (e : up m (cnot P Q R S) = floorH m (up m (cq P Q)) (up m (cq R S))) :
    6 ≤ Fintype.card ι * Fintype.card κ := by
  obtain ⟨a,b,c|c⟩ := hgt_V_17_minimum_dimension s t lo hi l r g f e
  · exact Nat.mul_le_mul c b
  · exact Nat.mul_le_mul a c


end FormalResearch.Quantum.Renyi.Petz
