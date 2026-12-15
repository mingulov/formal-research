import FormalResearch.Quantum.SixSquareHGT
import FormalResearch.Quantum.PetzSixDown

/-!
# Exact unrestricted entropy regions on the two outer squares

The one-sixth Petz CNOT and sixth-order sandwiched XOR formulations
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

theorem Match.squares (s : Match 6 P Q A B u) (t : Match 6 R S C D v)
    (e : Six.Squares (up 6 (cq P Q)) (up 6 (cq R S))) :
    Upper Six.bin Six.inv Six.conv (up 6 (cq P Q)) (up 6 (cq R S)) (up 6 (cnot P Q R S)) := by
  have n : 0 < (6:ℕ) := by decide
  rw [s.entropy_eq n,t.entropy_eq n] at e ⊢
  rw [s.cnot_output t n]
  have i := Six.squares_bound s.down.left s.down.right s.down.norm
    t.down.left t.down.right t.down.norm e
  unfold Six.output at i
  unfold output
  exact ⟨fun a => sub_le_sub_left (i.1 a) _,fun a => by linarith [i.2 a]⟩

theorem hgt_V_17_squares (s : State P Q) (t : State R S)
    (e : Six.Squares (up 6 (cq P Q)) (up 6 (cq R S))) :
    Upper Six.bin Six.inv Six.conv (up 6 (cq P Q)) (up 6 (cq R S)) (up 6 (cnot P Q R S)) :=
  (lifted_match (by decide : 0 < (6:ℕ)) s).squares (lifted_match (by decide) t) e

theorem Achieved.band_squares (h : Achieved 6 H G J) (e : Six.Squares H G) :
    Band 6 Six.bin Six.inv H G J := by
  obtain ⟨ι,κ,x,y,b,c,P,Q,R,S,s,t,rfl,rfl,rfl⟩ := h
  exact ⟨range_six s,range_six t,hgt_V_17_bec s t (by decide) (by decide),
    hgt_V_17_squares s t e⟩

theorem petz_squares_small (e : Six.Squares H G) :
    Small 6 H G J ↔ Band 6 Six.bin Six.inv H G J :=
  ⟨fun h => h.achieved.band_squares e,fun h => h.small (by decide) ordinary_six Six.bin_inv⟩

theorem petz_squares_region (e : Six.Squares H G) :
    Achieved 6 H G J ↔ Band 6 Six.bin Six.inv H G J :=
  ⟨fun h => h.band_squares e,fun h => ((petz_squares_small e).mpr h).achieved⟩

theorem petz_squares_compression (e : Six.Squares H G) :
    Achieved 6 H G J ↔ Small 6 H G J :=
  (petz_squares_region e).trans (petz_squares_small e).symm

theorem sandwiched_squares_region (e : Six.Squares H G) :
    DownAchieved 6 H G Z ↔ DownBand 6 Six.bin Six.inv H G Z := by
  rw [attainable_duality (by decide : 0 < (6:ℕ)),petz_squares_region e,band_duality]

theorem sandwiched_squares_small (e : Six.Squares H G) :
    DownSmall 6 H G Z ↔ DownBand 6 Six.bin Six.inv H G Z := by
  rw [small_duality (by decide : 0 < (6:ℕ)),petz_squares_small e,band_duality]

theorem sandwiched_squares_compression (e : Six.Squares H G) :
    DownAchieved 6 H G Z ↔ DownSmall 6 H G Z :=
  (sandwiched_squares_region e).trans (sandwiched_squares_small e).symm

end FormalResearch.Quantum.Renyi.Petz
