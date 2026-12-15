import FormalResearch.Discrete.FanFlipPivot

/-!
# A live pair at the prescribed rational density

Cloning respects both unit feasibility and its failure, and
no letter is globally rejected in either part.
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

variable {R' : (Fin 2 → V) → Prop} {A B : Type} [Fintype A] [Fintype B]


theorem flip_active (g : FlipRoom P b a τ u) (s : SlotRoom b u) :
    ActiveLetters (sides (exactSix g) (lateSix s)) (predicateSix (trimSix blockSix)) := by
  intro x
  constructor
  · obtain ⟨l,r⟩ := flip_rows s (exactSix g)
    rw [l,r]
    have n : 0 < b := by linarith only [s.1,s.2.1]
    dsimp only
    split_ifs <;> first | exact n | exact s.1 | exact zero_lt_one
  have v := g.1.2.1
  refine lt_of_lt_of_le v ?_
  change (exactSix g).p 0 ≤ (exactSix g).mass (fun i => trimSix blockSix i x)
  rw [← Law.mass_single]
  apply Law.mass_le
  rintro i rfl
  trivial

theorem flip_lift [Nonempty X] {f : Fin 2 → X → Fin 6}
    (hp : 0 < P) (g : FlipRoom P b a τ u) (s : SlotRoom b u)
    (e : (fun j => (uniform X).map (f j)) = sides (exactSix g) (lateSix s))
    (h : UnitChange D (sides (exactSix g) (lateSix s)) P
      (predicateSix (trimSix blockSix)) (predicateSix (trimSix spreadSix))) :
    ∃ R S, UnitSwitch D (fun _ => uniform X) P R S := by
  let p := fun _ : Fin 2 => uniform X
  have z₁ : (uniform X).map (f 1) = exactSix g := congrFun e 1
  have z₀ : (uniform X).map (f 0) = lateSix s := congrFun e 0
  obtain ⟨A,_,⟨a⟩⟩ := pair_uniform (f 1) 2 3 (by decide)
    (by rw [z₁]; exact g.1.2.2.1) (by rw [z₁]; rfl)
  obtain ⟨B,_,⟨b⟩⟩ := pair_uniform (f 0) 4 2 (by decide)
    (by rw [z₀]; exact s.1) (by rw [z₀]; rfl)
  obtain ⟨k,l,_,_,w,t⟩ := h
  apply mask_pivot (D:=D) a b P
  · rw [mask_empty,coarse_density,e,k]
  · intro j
    rw [mask_empty,cloned_row,cloned_column,e]
    exact ⟨(flip_active g s (f 1 j)).1,(flip_active g s (f 0 j)).2⟩
  · rw [mask_empty]
    intro m
    have v := coarse_atomic p f (predicateSix (trimSix blockSix)) m
    unfold p at v
    rw [e] at v
    exact t v
  rw [mask_full,clone_iff _ _ _ (by rw [e,l]; exact hp),e]
  exact w
end FormalResearch.Discrete.Paths.Fan
