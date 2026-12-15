import FormalResearch.Discrete.FanFlipBlocks

/-!
# One mask entry is one genuine switch

Inside the block all four cells change, outside they are fixed.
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

variable {f : Fin 2 → X → Fin 6}
variable (L₁ : TwinFiber (f 1) 2 3 A) (L₀ : TwinFiber (f 0) 4 2 B)


omit [Fintype X] [Fintype A] [Fintype B] in
theorem mask_step (M : Finset (A × B)) (a : A) (b : B) (h : (a,b) ∉ M) :
    OneSwitch (flipMask L₁ L₀ M) (flipMask L₁ L₀ (insert (a,b) M)) := by
  refine ⟨L₁.left a,L₁.right a,L₀.left b,L₀.right b,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    mask_off L₁ L₀ M a b⟩
  · intro l
    have e := congrArg (f 1) l
    rw [L₁.first,L₁.second] at e
    contradiction
  · intro l
    have e := congrArg (f 0) l
    rw [L₀.first,L₀.second] at e
    contradiction
  all_goals
    simp +decide [mask_hit,L₁.from_left,L₁.from_right,L₀.from_left,L₀.from_right,
      L₁.first,L₁.second,L₀.first,L₀.second,h,trimSix,blockSix,spreadSix,
      firstSix,lastSix,otherSix,commonSix]

omit [Fintype X] [Fintype A] [Fintype B] in
theorem mask_empty :
    flipMask L₁ L₀ ∅ = fun z => predicateSix (trimSix blockSix) (act f z) := by
  funext z; simp [flipMask]

omit [Fintype X] in
theorem mask_full :
    flipMask L₁ L₀ univ = fun z => predicateSix (trimSix spreadSix) (act f z) := by
  funext z; simp [flipMask]
end FormalResearch.Discrete.Paths.Fan
