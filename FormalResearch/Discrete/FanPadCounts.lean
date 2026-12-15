import FormalResearch.Discrete.FanSwitchRobust

/-!
# Faithful integer counts at arbitrary sizes

Feasibility of a target density means that the target number
of occupied cells is an integer.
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


def uniformPair (X : Type) [Fintype X] [Nonempty X] : Fin 2 → Law X := fun _ => uniform X

def FeasibleCount (n : ℕ) (P : ℝ) := ∃ m : ℕ, (m:ℝ) = P * (n:ℝ)^2

def occupied (R : (Fin 2 → X) → Prop) := univ.filter (fun z : X × X => hit R z.2 z.1)

theorem table_count (R : (Fin 2 → X) → Prop) :
    (occupied R).card = Fintype.card {z // R z} := by
  let f : {z : X × X // hit R z.2 z.1} ≃ {z // R z} := {
    toFun := fun x => ⟨sides x.val.1 x.val.2,x.property⟩
    invFun := fun y => ⟨(y.val 1,y.val 0),by
      have e : sides (y.val 1) (y.val 0) = y.val := by funext j; fin_cases j <;> rfl
      exact show R (sides (y.val 1) (y.val 0)) from e.symm ▸ y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun y => Subtype.ext (by funext j; fin_cases j <;> rfl)
  }
  have e := Fintype.card_congr f
  rw [Fintype.card_subtype] at e
  exact e

theorem uniform_count [Nonempty X] (R : (Fin 2 → X) → Prop) :
    ((occupied R).card:ℝ) = Paths.density (uniformPair X) R * (Fintype.card X:ℝ)^2 := by
  unfold uniformPair
  rw [table_count,Paths.density,block_uniform,mass_uniform,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,div_mul_cancel₀ _ (by positivity)]

theorem density_count_iff [Nonempty X] (R : (Fin 2 → X) → Prop) (P : ℝ) :
    Paths.density (uniformPair X) R = P ↔
      ((occupied R).card:ℝ) = P * (Fintype.card X:ℝ)^2 := by
  rw [uniform_count,mul_left_inj' (by positivity)]

theorem count_feasible [Nonempty X] (e : Paths.density (uniformPair X) H₁ = P) :
    FeasibleCount (Fintype.card X) P := ⟨_,(density_count_iff _ _).mp e⟩
end FormalResearch.Discrete.Paths.Fan
