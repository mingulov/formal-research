import FormalResearch.Discrete.FanTestRows

/-!
# Changing the parity without changing local bills

Within one observed row choose a hidden label and
flip the two associated bits at the distinguished column.
The map preserves membership of the common set.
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


omit [DecidableEq I] in
theorem test_mass_perm {w : Law V} {H F : V → Prop} (σ : Equiv.Perm V)
    (u : ∀ i, w.p i = w.p (σ i)) (e : ∀ i, H i ↔ F (σ i)) : w.mass H = w.mass F := by
  rw [Law.mass,Law.av,Law.mass,Law.av]
  exact Fintype.sum_equiv σ _ _ fun i => by rw [u i,e i]

theorem same_test_row (l : 2 < Fintype.card I) (a b : I) (x : TestLetter I) :
    let β := tagLater a b
    let G := fun δ => twoTable a b δ x
    let F := inCommon a b
    β.mass (G 0) = β.mass (G 1) ∧
    β.mass (fun y => G 0 y ∧ F y) = β.mass (fun y => G 1 y ∧ F y) := by
  obtain ⟨t,z,g⟩ := unused_label a {x} (by simp : ({x} : Finset _).card ≤ 1) l
  have r := swap_row (b:=b) z x
  have w := flat_swap (later_flat a b) a t
  constructor
  · exact test_mass_perm _ w (fun y => r y (g _ (mem_singleton_self _)))
  apply test_mass_perm _ w
  intro y
  exact and_congr (r y (g _ (mem_singleton_self _))) (by cases y <;> rfl)
end FormalResearch.Discrete.Paths.Fan
