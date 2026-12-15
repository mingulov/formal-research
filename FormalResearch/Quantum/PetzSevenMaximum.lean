import FormalResearch.Quantum.PetzSevenFull
import FormalResearch.Quantum.PetzMaximum

/-!
# Attainment by fair qubits at reciprocal order one-seventh

The same dimensions suffice for every point of the upper envelope.
The comparison class has no dimension or prior restrictions.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def JointOptima (H G : ℝ) :=
  ∃ P Q R S : Sq (Fin 2), FairBit P Q ∧ FairBit R S ∧ Swaps P Q ∧ Swaps R S ∧
    up 7 (cq P Q) = H ∧ up 7 (cq R S) = G ∧
      UpperExact Seven.bin Seven.inv Seven.conv H G (up 7 (cnot P Q R S))

theorem Attain.seven_of_exact {P Q R S : Sq (Fin 2)} (s : FairBit P Q) (t : FairBit R S)
    (x : up 7 (cq P Q) = H) (y : up 7 (cq R S) = G)
    (e : UpperExact Seven.bin Seven.inv Seven.conv H G (up 7 (cnot P Q R S))) :
    Attain 7 H G Seven.bin Seven.inv Seven.conv := by
  refine ⟨P,Q,R,S,s,t,x,y,e,?_⟩
  intro ι κ _ _ _ _ A B C D l f i j
  apply e.max
  rw [← i,← j]
  exact hgt_V_17_full_seven l f

theorem joint_optima (ha : 0 ≤ H) (hb : H ≤ log 2) (ga : 0 ≤ G) (gb : G ≤ log 2) :
    JointOptima H G := by
  rcases le_total (H+G) (log 2) with cut|cut
  · obtain ⟨a,b,c⟩ := Seven.bin_inv ha hb
    obtain ⟨d,e,f⟩ := Seven.bin_inv ga gb
    refine ⟨_,_,_,_,sym_fair a b 7,sym_fair d e 7,sym_swap 7 _,sym_swap 7 _,?_,?_,?_⟩
    · rw [symmetric_entropy a b (by decide),ordinary_seven,c]
    · rw [symmetric_entropy d e (by decide),ordinary_seven,f]
    rw [symmetric_output (by decide) a b d e,ordinary_seven,c,f]
    refine ⟨fun _ => rfl,?_⟩
    intro k
    have j := Seven.seam (le_antisymm cut k)
    rw [Seven.pscBound] at j
    change H+G - Seven.bin (Seven.conv _ _) = _
    linarith
  · obtain ⟨a,b,c⟩ := Seven.bin_inv (sub_nonneg.mpr hb) (sub_le_self _ ha)
    obtain ⟨d,e,f⟩ := Seven.bin_inv (sub_nonneg.mpr gb) (sub_le_self _ ga)
    refine ⟨_,_,_,_,phase_bit a b,phase_bit d e,phase_involution _,phase_involution _,?_,?_,?_⟩
    · rw [phase_entropy a b (by decide),ordinary_seven,c,sub_sub_cancel]
    · rw [phase_entropy d e (by decide),ordinary_seven,f,sub_sub_cancel]
    rw [phase_output (by decide) a b d e,ordinary_seven]
    refine ⟨?_,fun _ => rfl⟩
    intro k
    have j := Seven.seam (le_antisymm k cut)
    rw [Seven.pscBound] at j
    change log 2 - Seven.bin (Seven.conv _ _) = _
    linarith


theorem hgt_V_17_seven_maximum (ha : 0 ≤ H) (hb : H ≤ log 2) (ga : 0 ≤ G) (gb : G ≤ log 2) :
    Attain 7 H G Seven.bin Seven.inv Seven.conv := by
  obtain ⟨P,Q,R,S,h,g,_,_,x,y,e⟩ := joint_optima ha hb ga gb
  exact Attain.seven_of_exact h g x y e

end FormalResearch.Quantum.Renyi.Petz

