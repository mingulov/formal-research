import FormalResearch.Quantum.PetzErasureCost

/-!
# Fair qutrit witnesses for the sharp lower bound

Two pure revealing symbols and one common symbol realize every
prescribed entropy. The comparison allows arbitrary finite competitors.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {H G : ℝ}

def FairBit (P Q : Sq ι) := State P Q ∧ P.trace = 1/2 ∧ Q.trace = 1/2

def axis (i : Fin 3) (q : ℝ) : Sq (Fin 3) :=
  diagonal (fun j => if i=j then (q:ℂ) else 0)

theorem axis_trace (i : Fin 3) (q : ℝ) : (axis i q).trace = (q:ℂ) := by
  simp [axis,Matrix.trace]

theorem axis_pos (i : Fin 3) {q : ℝ} (h : 0 ≤ q) : (axis i q).PosSemidef := by
  rw [axis,posSemidef_diagonal_iff]
  intro j
  split <;> simp [Complex.nonneg_iff,h]

theorem axis_orth {i j : Fin 3} (h : i ≠ j) (q r : ℝ) : axis i q * axis j r = 0 := by
  rw [axis,axis,diagonal_mul_diagonal]
  ext a b
  by_cases k : i = a
  · have l : j ≠ a := by intro e; exact h (k.trans e.symm)
    simp [diagonal_apply,l]
  · simp [diagonal_apply,k]

theorem erasure_model (hm : 1 < m) (l : 0 ≤ H) (r : H ≤ log 2) :
    ∃ P Q : Sq (Fin 3), FairBit P Q ∧ ErasureExperiment P Q ∧ up m (cq P Q) = H := by
  let c := common m H
  let A := axis 0 (1/2-c)
  let B := axis 1 (1/2-c)
  let C := axis 2 c
  obtain ⟨i,j⟩ := common_range hm l r
  have t : OrthogonalStates A B C := ⟨axis_pos _ (sub_nonneg.mpr j),
    axis_pos _ (sub_nonneg.mpr j),axis_pos _ i,axis_orth (by decide) _ _,
    axis_orth (by decide) _ _,axis_orth (by decide) _ _⟩
  have p : (A+C).trace = 1/2 := by unfold A C; rw [trace_add,axis_trace,axis_trace]; push_cast; ring
  have q : (B+C).trace = 1/2 := by unfold B C; rw [trace_add,axis_trace,axis_trace]; push_cast; ring
  have z : (A+C+(B+C)).trace = 1 := by rw [trace_add,p,q]; norm_num
  exact ⟨A+C,B+C,⟨⟨t.1.add t.2.2.1,t.2.1.add t.2.2.1,z⟩,p,q⟩,⟨A,B,C,t,rfl,rfl⟩,
    erasure_entropy t hm z (by unfold C c; rw [axis_trace,Complex.ofReal_re])⟩

theorem hgt_V_17_minimum (lo : 4 ≤ m) (hi : m ≤ 7)
    (l : 0 ≤ H) (r : H ≤ log 2) (g : 0 ≤ G) (f : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 3), FairBit P Q ∧ FairBit R S ∧
      ErasureExperiment P Q ∧ ErasureExperiment R S ∧
      up m (cq P Q) = H ∧ up m (cq R S) = G ∧ up m (cnot P Q R S) = floorH m H G ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), State A B → State C D →
        up m (cq A B) = H → up m (cq C D) = G →
        up m (cnot P Q R S) ≤ up m (cnot A B C D) := by
  obtain ⟨P,Q,a,x,p⟩ := erasure_model (by omega : 1 < m) l r
  obtain ⟨R,S,b,y,q⟩ := erasure_model (by omega : 1 < m) g f
  have z := (hgt_V_17_bec_iff a.1 b.1 lo hi).mpr (Or.inl x)
  rw [p,q] at z
  refine ⟨P,Q,R,S,a,b,x,y,p,q,z,?_⟩
  intro ι κ _ _ _ _ A B C D s t k w
  rw [z,← k,← w]
  exact hgt_V_17_bec s t lo hi


end FormalResearch.Quantum.Renyi.Petz
