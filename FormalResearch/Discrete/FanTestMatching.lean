import FormalResearch.Discrete.FanTestLocal

/-!
# All two-sided indexed pattern counts

Within each class the weights are constant in the hidden
sign vector. This is the only assumption on the priors.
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


def FlatTags (w : Law (TestLetter I)) :=
  ∀ i (x y : EvenTag I), w.p (.inr (i,x)) = w.p (.inr (i,y))

theorem flat_swap {w : Law (TestLetter I)} (h : FlatTags w) (a t : I) (y : TestLetter I) :
    w.p y = w.p (swapPerm a t y) := by
  rcases y with y|⟨j,y⟩
  · rfl
  exact h j y _

theorem row_matching {w : Law (TestLetter I)} (h : FlatTags w)
    (l : k+1 < Fintype.card I) (a b : I) :
    TestWitness k w (twoTable a b 0) (twoTable a b 1) := by
  intro S s
  obtain ⟨t,z,g⟩ := unused_label a S s l
  exact ⟨swapPerm a t,flat_swap h a t,fun x u y => swap_row z x y (g x u)⟩

theorem column_matching {w : Law (TestLetter I)} (h : FlatTags w)
    (l : k+1 < Fintype.card I) (a b : I) :
    TestWitness k w (fun y x => twoTable a b 0 x y) (fun y x => twoTable a b 1 x y) := by
  intro S s
  obtain ⟨t,z,g⟩ := unused_label a S s l
  exact ⟨swapPerm a t,flat_swap h a t,fun y u x => swap_column z x y (g y u)⟩

theorem parity_clone [Nonempty X] {α β : Law (TestLetter I)} (a b : I)
    (u : FlatTags α) (v : FlatTags β) (l : k+1 < Fintype.card I)
    (f : Fin 2 → X → TestLetter I)
    (e : (fun j => (uniform X).map (f j)) = sides α β) :
    DoublePatterns k (fun z => parityRule a b 0 (act f z)) (fun z => parityRule a b 1 (act f z)) :=
  double_clone (R:=parityRule a b 0) (R':=parityRule a b 1) f e
    (row_matching v l a b) (column_matching u l a b)
end FormalResearch.Discrete.Paths.Fan
