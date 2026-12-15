import FormalResearch.Quantum.PetzSixClass

/-!
# Witnesses within the two order-six model classes

The fixed qubit can be taken on the classical arc, respectively
on the pure-state arc. Only the qutrit changes with the target J.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem sym_commute (m : ℕ) (s : ℝ) : Commute (sym₀ m s) (sym₁ m s) := by
  have g : Commute (bsc₀ s) (bsc₁ s) := by
    rw [Commute,SemiconjBy,bsc₀,bsc₁,mat_mul,mat_mul]
    simp [mul_comm]
  exact ((g.pow_pow m m).smul_left _).smul_right _

theorem phase_aligned (a : 0 ≤ s) (b : s ≤ 1/2) : Aligned (phase₀ s) (phase₁ s) := by
  have f := phase_fair a b
  have h : Six.PureState (ray (ket s)) := ⟨_,rfl⟩
  have g : Six.PureState (ray (mirror s)) := ⟨_,rfl⟩
  apply Aligned.scale
  rw [Aligned,← Matrix.mul_assoc,h.idem f.lt,Matrix.mul_assoc,g.idem f.rt]

theorem ordinary_six : ordinary 6 = Six.bin := by
  funext r
  norm_num [ordinary,z,Six.bin]

def Model.small (k : Model) (H G J : ℝ) :=
  ∃ R S : Sq (Fin 2), FairBit R S ∧ Swaps R S ∧ k.petz R S ∧ up 6 (cq R S) = G ∧
    WithPartner 6 R S H J

variable {J : ℝ}

theorem classical_arc (a : 0 ≤ H ∧ H ≤ log 2) (c : 0 ≤ G ∧ G ≤ log 2)
    (l : floorH 6 H G ≤ J) (u : J ≤ H+G-directH H G) :
    Model.classical.small H G J := by
  obtain ⟨r,t,x⟩ := Six.bin_inv a.1 a.2
  obtain ⟨s,w,y⟩ := Six.bin_inv c.1 c.2
  refine ⟨_,_,sym_fair s w 6,sym_swap _ _,sym_commute _ _,?_,
    symmetric_segment (by decide) r t s w ?_ ?_ l ?_⟩
  · rw [symmetric_entropy s w (by decide),ordinary_six,y]
  · rw [ordinary_six,x]
  · rw [ordinary_six,y]
  · rw [ordinary_six]
    exact u

theorem aligned_arc (a : 0 ≤ H ∧ H ≤ log 2) (c : 0 ≤ G ∧ G ≤ log 2)
    (l : floorH 6 H G ≤ J) (u : J ≤ log 2-pureH H G) :
    Model.aligned.small H G J := by
  obtain ⟨r,t,x⟩ := Six.bin_inv (sub_nonneg.mpr a.2) (sub_le_self _ a.1)
  obtain ⟨s,w,y⟩ := Six.bin_inv (sub_nonneg.mpr c.2) (sub_le_self _ c.1)
  refine ⟨_,_,phase_bit s w,phase_involution _,phase_aligned s w,?_,
    phase_segment (by decide) r t s w ?_ ?_ l ?_⟩
  · rw [phase_entropy s w (by decide),ordinary_six,y,sub_sub_cancel]
  · rw [ordinary_six,x,sub_sub_cancel]
  · rw [ordinary_six,y,sub_sub_cancel]
  · rw [ordinary_six]
    exact u

theorem Model.fill {k : Model} (h : k.band H G J) : k.small H G J := by
  obtain ⟨a,c,l,u⟩ := h
  cases k
  · exact classical_arc a c l u
  · exact aligned_arc a c l u
  · change Upper Six.bin Six.inv conv H G J at u
    rcases le_total (H+G) (log 2) with e|e
    · obtain ⟨R,S,f,w,g,z,j⟩ := classical_arc a c l (u.1 e)
      exact ⟨R,S,f,w,Or.inl g,z,j⟩
    · obtain ⟨R,S,f,w,g,z,j⟩ := aligned_arc a c l (u.2 e)
      exact ⟨R,S,f,w,Or.inr g,z,j⟩

end FormalResearch.Quantum.Renyi.Petz
