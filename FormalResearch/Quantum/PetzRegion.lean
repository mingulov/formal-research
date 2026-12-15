import FormalResearch.Quantum.PetzBand

/-!
# The complete attainable region for Petz α = 1/4, 1/5

A finite pair with any priors exists exactly for the triples in the
scalar band. Restricting to fair swapping-symmetric experiments on
one qutrit and one qubit does not change this region.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


variable {J : ℝ}

theorem ordinary_four : ordinary 4 = bin := by
  funext r
  norm_num [ordinary,z,bin]

theorem range_four (s : State P Q) : 0 ≤ up 4 (cq P Q) ∧ up 4 (cq P Q) ≤ log 2 := by
  have n : 0 < (4:ℕ) := by decide
  have a := lifted_match n s
  rw [a.entropy_eq n]
  exact input_range a.down.left a.down.right a.down.norm

theorem Achieved.band_four (h : Achieved 4 H G J) : Band 4 bin Lower.inv H G J := by
  obtain ⟨ι,κ,x,y,e,f,P,Q,R,S,s,t,rfl,rfl,rfl⟩ := h
  exact ⟨range_four s,range_four t,hgt_V_17_bec s t (by decide) (by decide),
    hgt_V_17_four s t⟩

theorem petz_four_small :
    Small 4 H G J ↔ Band 4 bin Lower.inv H G J :=
  ⟨fun h => h.achieved.band_four,fun h =>
    h.small (by decide) ordinary_four bin_inv⟩

theorem petz_four_region :
    Achieved 4 H G J ↔ Band 4 bin Lower.inv H G J :=
  ⟨Achieved.band_four,fun h => (petz_four_small.mpr h).achieved⟩

theorem petz_four_compression : Achieved 4 H G J ↔ Small 4 H G J :=
  petz_four_region.trans petz_four_small.symm

theorem ordinary_five : ordinary 5 = Five.bin := by
  funext r
  norm_num [ordinary,z,Five.bin]

theorem range_five (s : State P Q) : 0 ≤ up 5 (cq P Q) ∧ up 5 (cq P Q) ≤ log 2 := by
  have n : 0 < (5:ℕ) := by decide
  have a := lifted_match n s
  rw [a.entropy_eq n]
  exact Five.input_range a.down.left a.down.right a.down.norm

theorem Achieved.band_five (h : Achieved 5 H G J) : Band 5 Five.bin Five.inv H G J := by
  obtain ⟨ι,κ,x,y,e,f,P,Q,R,S,s,t,rfl,rfl,rfl⟩ := h
  exact ⟨range_five s,range_five t,hgt_V_17_bec s t (by decide) (by decide),
    hgt_V_17_five s t⟩

theorem petz_five_small :
    Small 5 H G J ↔ Band 5 Five.bin Five.inv H G J :=
  ⟨fun h => h.achieved.band_five,fun h =>
    h.small (by decide) ordinary_five Five.bin_inv⟩

theorem petz_five_region :
    Achieved 5 H G J ↔ Band 5 Five.bin Five.inv H G J :=
  ⟨Achieved.band_five,fun h => (petz_five_small.mpr h).achieved⟩

theorem petz_five_compression : Achieved 5 H G J ↔ Small 5 H G J :=
  petz_five_region.trans petz_five_small.symm

end FormalResearch.Quantum.Renyi.Petz
