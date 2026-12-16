import FormalResearch.Discrete.FanFlipStep

/-!
# Selecting the first unit-cap switch

The intermediate optima need not be monotone. Only endpoint
feasibility and the one-entry switch law are used.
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


def ActiveLetters (p : Fin 2 → Law X) (R : (Fin 2 → X) → Prop) :=
  ∀ x, 0 < rowMass p R x ∧ 0 < columnMass p R x

def UnitSwitch (D : Pattern 2 I E) (p : Fin 2 → Law X) (P : ℝ)
    (R S : (Fin 2 → X) → Prop) :=
  OneSwitch R S ∧ ActiveLetters p R ∧ UnitChange D p P R S

omit [Fintype A] [Fintype B] in
theorem mask_constant [Nonempty X] (M : Finset (A × B)) :
    let p := fun _ : Fin 2 => uniform X
    let r := flipMask L₁ L₀ ∅
    let s := flipMask L₁ L₀ M
    rowMass p s = rowMass p r ∧ columnMass p s = columnMass p r ∧
      Paths.density p s = Paths.density p r := by
  induction M using Finset.induction_on with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | insert x M h ih =>
    obtain ⟨a,b⟩ := x
    obtain ⟨k,l,m⟩ := switch_margins (mask_step L₁ L₀ M a b h)
    exact ⟨k.symm.trans ih.1,l.symm.trans ih.2.1,m.symm.trans ih.2.2⟩

theorem mask_pivot [Nonempty X] (P : ℝ) :
    let p := fun _ : Fin 2 => uniform X
    let r := flipMask L₁ L₀ ∅
    Paths.density p r = P → ActiveLetters p r → ¬Atomic D p r 1 →
    Atomic D p (flipMask L₁ L₀ univ) 1 →
      ∃ R S, UnitSwitch D p P R S := by
  intro p r e l k
  suffices ∀ M, Atomic D p (flipMask L₁ L₀ M) 1 → ∃ R S, UnitSwitch D p P R S from this univ
  intro M
  induction M using Finset.induction_on with
  | empty => exact fun m => False.elim (k m)
  | insert x M h ih =>
    intro t
    by_cases w : Atomic D p (flipMask L₁ L₀ M) 1
    · exact ih w
    obtain ⟨a,b⟩ := x
    have z := mask_step L₁ L₀ M a b h
    obtain ⟨i,j,q⟩ := switch_margins z
    obtain ⟨u,v,c⟩ := mask_constant L₁ L₀ M
    have y := c.trans e
    refine ⟨_,_,z,?_,y,q.symm.trans y,i,j,t,w⟩
    intro x
    rw [u,v]
    exact l x
end FormalResearch.Discrete.Paths.Fan
