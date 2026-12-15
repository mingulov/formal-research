import FormalResearch.Quantum.SevenFull
import FormalResearch.Quantum.PetzDownRegion

/-!
# Exact unrestricted entropy regions for order seven and reciprocal one-seventh

The one-seventh Petz CNOT and seventh-order sandwiched XOR formulations
both have fair 3 by 2 realizations of every attainable triple.
The dimension bound is about three entropies, not the channels.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


variable {J Z : ℝ} {C D : Sq κ} {u v : ℝ}

theorem ordinary_seven : ordinary 7 = Seven.bin := by
  funext r
  norm_num [ordinary,z,Seven.bin]

theorem range_seven (s : State P Q) : 0 ≤ up 7 (cq P Q) ∧ up 7 (cq P Q) ≤ log 2 := by
  have n : 0 < (7:ℕ) := by decide
  have a := lifted_match n s
  rw [a.entropy_eq n]
  exact Seven.input_range a.down.left a.down.right a.down.norm

theorem Match.full_seven (s : Match 7 P Q A B u) (t : Match 7 R S C D v) :
    Upper Seven.bin Seven.inv Seven.conv (up 7 (cq P Q)) (up 7 (cq R S)) (up 7 (cnot P Q R S)) := by
  have n : 0 < (7:ℕ) := by decide
  rw [s.entropy_eq n,t.entropy_eq n]
  rw [s.cnot_output t n]
  have i := Seven.full_bound s.down.left s.down.right s.down.norm
    t.down.left t.down.right t.down.norm
  unfold Seven.output at i
  unfold output
  exact ⟨fun a => sub_le_sub_left (i.1 a) _,fun a => by linarith [i.2 a]⟩

theorem hgt_V_17_full_seven (s : State P Q) (t : State R S) :
    Upper Seven.bin Seven.inv Seven.conv (up 7 (cq P Q)) (up 7 (cq R S)) (up 7 (cnot P Q R S)) :=
  (lifted_match (by decide : 0 < (7:ℕ)) s).full_seven (lifted_match (by decide) t)

theorem Achieved.band_full_seven (h : Achieved 7 H G J) :
    Band 7 Seven.bin Seven.inv H G J := by
  obtain ⟨ι,κ,x,y,b,c,P,Q,R,S,s,t,rfl,rfl,rfl⟩ := h
  exact ⟨range_seven s,range_seven t,hgt_V_17_bec s t (by decide) (by decide),
    hgt_V_17_full_seven s t⟩

theorem petz_full_seven_small :
    Small 7 H G J ↔ Band 7 Seven.bin Seven.inv H G J :=
  ⟨fun h => h.achieved.band_full_seven,fun h => h.small (by decide) ordinary_seven Seven.bin_inv⟩

theorem petz_full_seven_region :
    Achieved 7 H G J ↔ Band 7 Seven.bin Seven.inv H G J :=
  ⟨fun h => h.band_full_seven,fun h => (petz_full_seven_small.mpr h).achieved⟩

theorem petz_full_seven_compression :
    Achieved 7 H G J ↔ Small 7 H G J :=
  petz_full_seven_region.trans petz_full_seven_small.symm

theorem sandwiched_full_seven_region :
    DownAchieved 7 H G Z ↔ DownBand 7 Seven.bin Seven.inv H G Z := by
  rw [attainable_duality (by decide : 0 < (7:ℕ)),petz_full_seven_region,band_duality]

theorem sandwiched_full_seven_small :
    DownSmall 7 H G Z ↔ DownBand 7 Seven.bin Seven.inv H G Z := by
  rw [small_duality (by decide : 0 < (7:ℕ)),petz_full_seven_small,band_duality]

theorem sandwiched_full_seven_compression :
    DownAchieved 7 H G Z ↔ DownSmall 7 H G Z :=
  sandwiched_full_seven_region.trans sandwiched_full_seven_small.symm

end FormalResearch.Quantum.Renyi.Petz
