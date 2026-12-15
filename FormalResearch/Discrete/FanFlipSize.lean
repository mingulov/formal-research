import FormalResearch.Discrete.FanFlipLift

/-!
# Switches at every multiple of one base size

Take the extra uniform product before following the path of
individual switches. Only four cells change even at large sizes.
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


theorem clone_repeat [Nonempty X] (f : Fin 2 → X → V)
    (e : (fun j => (uniform X).map (f j)) = p) (k : ℕ) [NeZero k] :
    ∃ h : Fin 2 → Fin (Fintype.card X*k) → V,
      let w := uniform (Fin (Fintype.card X*k))
      (fun j => w.map (h j)) = p := by
  have n : 0 < k := NeZero.pos k
  let Y := Fin (Fintype.card X*k)
  have a : Fintype.card Y = Fintype.card (X × Fin k) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  let g := Fintype.equivOfCardEq a
  refine ⟨fun j x => f j (g x).1,?_⟩
  intro w
  rw [← e]
  funext j
  apply same_law
  intro i
  rw [← Law.mass_single,Law.mass_map,← Law.mass_single,Law.mass_map,Law.mass,Law.av,
    Law.mass,Law.av]
  let m (x : X × Fin k) := (Fintype.card Y : ℝ)⁻¹ * (if f j x.1 = i then 1 else 0)
  rw [show (∑ x : Y, w.p x * (if f j (g x).1=i then 1 else 0 : ℝ)) = ∑ x, m x from
    g.sum_comp m,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases h : f j x=i <;> simp [m,uniform,a,Fintype.card_prod,h]
  field_simp
end FormalResearch.Discrete.Paths.Fan
