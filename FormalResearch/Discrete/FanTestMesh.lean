import FormalResearch.Discrete.FanTestGrid

/-!
# A denominator linear in the number of labels

Even though there are exponentially many tag columns,
each trade block is accepted in full, in half, or not at all.
The row mesh will therefore be much coarser than the atom mesh.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}


def rowMesh (I : Type) [Fintype I] := 96*(Fintype.card I+1)

def tagTokens (I : Type) [Fintype I] [DecidableEq I] :=
  1000*(Fintype.card I+2)*Fintype.card (EvenTag I)

def fillerIndex (I : Type) [Fintype I] := 14*Fintype.card I+10

def accountMesh (I : Type) [Fintype I] [DecidableEq I] :=
  tagTokens I*(rowMesh I*rowMesh I)

def cloneWidth (I : Type) [Fintype I] [DecidableEq I] := accountMesh I * fillerIndex I

theorem token_mesh (I : Type) [Fintype I] [DecidableEq I] :
    TestGrid (tagTokens I) (tokenSize I) := by
  have t : 0 < Fintype.card (EvenTag I) := Fintype.card_pos_iff.mpr ⟨zeroTag I⟩
  have h := tg_inv (by unfold tagTokens; positivity : 0 < tagTokens I)
  simpa only [tokenSize,tagTokens,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using h

theorem cloneWidth_pos (I : Type) [Fintype I] [DecidableEq I] : 0 < cloneWidth I := by
  have t : 0 < Fintype.card (EvenTag I) := Fintype.card_pos_iff.mpr ⟨zeroTag I⟩
  unfold cloneWidth accountMesh tagTokens rowMesh fillerIndex
  positivity

omit [DecidableEq I] in
theorem mesh_base (I : Type) [Fintype I] {x : ℝ} (t : TestGrid 48 x) : TestGrid (rowMesh I) x :=
  tg_extend t (dvd_mul_of_dvd_left (by decide : 48 ∣ 96) _)

omit [DecidableEq I] in
theorem mesh_marker (I : Type) [Fintype I] : TestGrid (rowMesh I) (markerSize I) := by
  refine ⟨4,?_⟩
  unfold rowMesh markerSize
  push_cast
  field_simp
  ring

omit [DecidableEq I] in
theorem mesh_slot_half (a b i : I) : TestGrid (rowMesh I) (tagSlots a b i / 2) := by
  unfold tagSlots
  split
  · refine ⟨1,?_⟩
    unfold rowMesh markerSize
    push_cast
    field_simp
    ring
  refine ⟨2,?_⟩
  unfold rowMesh markerSize
  push_cast
  field_simp
  ring

omit [DecidableEq I] in
theorem mesh_slot (a b i : I) : TestGrid (rowMesh I) (tagSlots a b i) := by
  have u := mesh_slot_half a b i
  simpa using tg_add u u

omit [DecidableEq I] in
theorem mesh_filler (I : Type) [Fintype I] :
    ((rowMesh I:ℕ):ℝ)*(1/6-markerSize I-1/48) = fillerIndex I := by
  unfold rowMesh markerSize fillerIndex
  push_cast
  field_simp
  ring
end FormalResearch.Discrete.Paths.Fan
