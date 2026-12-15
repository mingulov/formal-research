import FormalResearch.Discrete.FanTestParity

/-!
# A two-sided parity table

The two tables differ only on one block. The ordinary rows
and the marker columns depend on labels, not on the hidden
signs being switched.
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


def inTrade (a b j : I) := j = a ∨ j = b

def inCommon (a b : I) : TestLetter I → Prop
  | .inl h => h=0 ∨ h=1
  | .inr (j,_) => inTrade a b j

def cluster (j : I) : TestLetter I → Prop
  | .inl _ => False
  | .inr (i,_) => i = j

def plainRow (a b : I) (i : Fin 6) (y : TestLetter I) :=
  if i=0 then True else
  if i=1 then inCommon a b y else
  if i=2 then y = .inl 0 else
  if i=3 then y = .inl 0 ∨ y = .inl 1 else
  if i=4 then inCommon a b y ∧ ¬cluster a y else inCommon a b y ∧ ¬cluster b y

def quietTag (a b : I) (x : EvenTag I) := ∀ j, ¬inTrade a b j → x.val j = 0

def tagRow (a b : I) (δ : ZMod 2) (i : I) (x : EvenTag I) : TestLetter I → Prop
  | .inl h => h=2
  | .inr (j,y) =>
    if inTrade a b j then x.val j + y.val i = (if i=a ∧ j=a then δ else 0)
    else x.val j = 1

def twoTable (a b : I) (δ : ZMod 2) : TestLetter I → TestLetter I → Prop
  | .inl h => plainRow a b h
  | .inr (i,x) => tagRow a b δ i x

def parityRule (a b : I) (δ : ZMod 2) (z : Fin 2 → TestLetter I) :=
  twoTable a b δ (z 1) (z 0)

def indexLabel (a : I) : TestLetter I → I
  | .inl _ => a
  | .inr (i,_) => i

def swapTag (a t : I) : TestLetter I → TestLetter I
  | .inl h => .inl h
  | .inr (i,x) => .inr (i,if i=a then tagFlip a t x else x)

theorem swap_twice (a t : I) : Function.Involutive (swapTag a t) := by
  rintro (h|⟨j,y⟩)
  · rfl
  by_cases e : j = a
  · simp [swapTag,e,tag_twice a t y]
  simp [swapTag,e]

def swapPerm (a t : I) : Equiv.Perm (TestLetter I) := (swap_twice a t).toPerm _
end FormalResearch.Discrete.Paths.Fan
