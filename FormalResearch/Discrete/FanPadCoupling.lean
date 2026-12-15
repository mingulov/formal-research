import FormalResearch.Discrete.FanPadSwitch

/-!
# Coupling the old and padded uniform priors

Use the old letter itself throughout the old square.
A new letter receives an independent shadow in the old alphabet.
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

variable {H₁ H₂ : (Fin 2 → X) → Prop} {M : Finset ((X ⊕ Y) × (X ⊕ Y))}


abbrev Coupled (X Y : Type) := (X ⊕ Y) × X

def oldLetter (a : Coupled X Y) : X :=
  match a.1 with
  | .inl x => x
  | .inr _ => a.2

def addedLetter (a : Coupled X Y) : Prop :=
  match a.1 with
  | .inl _ => False
  | .inr _ => True

theorem coupled_old (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] :
    (uniform (Coupled X Y)).map oldLetter = uniform X := by
  apply same_law
  intro i
  rw [← Law.mass_single,Law.mass_map,Law.mass,Law.av,Fintype.sum_prod_type,Fintype.sum_sum_type]
  let c := (Fintype.card (Coupled X Y):ℝ)⁻¹
  change (∑ x : X, ∑ _ : X, c * (if x=i then 1 else 0)) +
    (∑ _ : Y, ∑ x : X, c * (if x=i then 1 else 0)) = (Fintype.card X:ℝ)⁻¹
  simp [c,Coupled,mul_ite,sum_ite_eq']
  field_simp

theorem coupled_new (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] :
    (uniform (Coupled X Y)).map Prod.fst = uniform (X ⊕ Y) := by
  apply same_law
  intro i
  rw [← Law.mass_single,Law.mass_map,Law.mass,Law.av,Fintype.sum_prod_type]
  simp [uniform,mul_ite,sum_ite_eq']

theorem added_mass (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] :
    (uniform (Coupled X Y)).mass addedLetter =
      (Fintype.card Y:ℝ) / Fintype.card (X ⊕ Y) := by
  rw [Law.mass,Law.av,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp [uniform,addedLetter]
  field_simp
end FormalResearch.Discrete.Paths.Fan
