import FormalResearch.Quantum.PetzSixFull
import FormalResearch.Quantum.PetzMaximum

/-!
# Attainment by fair qubits at reciprocal order one-sixth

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


theorem Attain.six_of_exact {P Q R S : Sq (Fin 2)} (s : FairBit P Q) (t : FairBit R S)
    (x : up 6 (cq P Q) = H) (y : up 6 (cq R S) = G)
    (e : UpperExact Six.bin Six.inv Six.conv H G (up 6 (cnot P Q R S))) :
    Attain 6 H G Six.bin Six.inv Six.conv := by
  refine ⟨P,Q,R,S,s,t,x,y,e,?_⟩
  intro ι κ _ _ _ _ A B C D l f i j
  apply e.max
  rw [← i,← j]
  exact hgt_V_17_full_six l f

theorem hgt_V_17_six_maximum (ha : 0 ≤ H) (hb : H ≤ log 2) (ga : 0 ≤ G) (gb : G ≤ log 2) :
    Attain 6 H G Six.bin Six.inv Six.conv := by
  rcases le_total (H+G) (log 2) with cut|cut
  · obtain ⟨a,b,c⟩ := Six.bin_inv ha hb
    obtain ⟨d,e,f⟩ := Six.bin_inv ga gb
    refine Attain.six_of_exact (sym_fair a b 6) (sym_fair d e 6) ?_ ?_ ?_
    · rw [symmetric_entropy a b (by decide),ordinary_six,c]
    · rw [symmetric_entropy d e (by decide),ordinary_six,f]
    rw [symmetric_output (by decide) a b d e,ordinary_six,c,f]
    refine ⟨fun _ => rfl,?_⟩
    intro k
    have j := Six.seam (le_antisymm cut k)
    rw [Six.pscBound] at j
    change H+G - Six.bin (Six.conv _ _) = _
    linarith
  · obtain ⟨a,b,c⟩ := Six.bin_inv (sub_nonneg.mpr hb) (sub_le_self _ ha)
    obtain ⟨d,e,f⟩ := Six.bin_inv (sub_nonneg.mpr gb) (sub_le_self _ ga)
    refine Attain.six_of_exact (phase_bit a b) (phase_bit d e) ?_ ?_ ?_
    · rw [phase_entropy a b (by decide),ordinary_six,c,sub_sub_cancel]
    · rw [phase_entropy d e (by decide),ordinary_six,f,sub_sub_cancel]
    rw [phase_output (by decide) a b d e,ordinary_six]
    refine ⟨?_,fun _ => rfl⟩
    intro k
    have j := Six.seam (le_antisymm k cut)
    rw [Six.pscBound] at j
    change log 2 - Six.bin (Six.conv _ _) = _
    linarith


end FormalResearch.Quantum.Renyi.Petz

