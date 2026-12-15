import FormalResearch.Quantum.PetzSegments

/-!
# Sufficiency of the two scalar inequalities

The lower erasure constraint and the two inclusive upper constraints
suffice for a fair qutrit–qubit realization, given an ordinary
binary entropy inverse. Inputs need not be limited to a single order.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def Band (m : ℕ) (b i : ℝ → ℝ) (H G J : ℝ) :=
  (0 ≤ H ∧ H ≤ log 2) ∧ (0 ≤ G ∧ G ≤ log 2) ∧ floorH m H G ≤ J ∧ Upper b i conv H G J

def Achieved (m : ℕ) (H G J : ℝ) :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : DecidableEq ι) (_ : DecidableEq κ)
    (P Q : Sq ι) (R S : Sq κ), State P Q ∧ State R S ∧ up m (cq P Q) = H ∧
      up m (cq R S) = G ∧ up m (cnot P Q R S) = J

variable {J : ℝ} {b i : ℝ → ℝ}

theorem Small.achieved (h : Small m H G J) : Achieved m H G J := by
  obtain ⟨R,S,g,_,y,P,Q,f,_,x,z⟩ := h
  exact ⟨FlagQubit,Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,
    P,Q,R,S,f.1,g.1,x,y,z⟩

theorem Band.small (h : Band m b i H G J) (hm : 1 < m)
    (ord : ordinary m = b)
    (rev : ∀ {x : ℝ}, 0 ≤ x → x ≤ log 2 → 0 ≤ i x ∧ i x ≤ 1/2 ∧ b (i x) = x) :
    Small m H G J := by
  obtain ⟨⟨a,d⟩,⟨c,f⟩,l,u,v⟩ := h
  rcases le_total (H+G) (log 2) with e|e
  · obtain ⟨r,t,x⟩ := rev a d
    obtain ⟨s,w,y⟩ := rev c f
    refine ⟨_,_,sym_fair s w m,sym_swap _ _,?_,symmetric_segment hm r t s w ?_ ?_ l ?_⟩
    · rw [symmetric_entropy s w (by omega),ord,y]
    · rw [ord,x]
    · rw [ord,y]
    · rw [ord]
      exact u e
  · obtain ⟨r,t,x⟩ := rev (sub_nonneg.mpr d) (sub_le_self _ a)
    obtain ⟨s,w,y⟩ := rev (sub_nonneg.mpr f) (sub_le_self _ c)
    refine ⟨_,_,phase_bit s w,phase_involution _,?_,phase_segment hm r t s w ?_ ?_ l ?_⟩
    · rw [phase_entropy s w (by omega),ord,y,sub_sub_cancel]
    · rw [ord,x,sub_sub_cancel]
    · rw [ord,y,sub_sub_cancel]
    · rw [ord]
      exact v e

end FormalResearch.Quantum.Renyi.Petz
