import FormalResearch.Discrete.FanSensitivityValue

/-!
# The probability of changing a single edge

Project the product prior onto one endpoint in each part.
The sampler pays the path price on this one transversal.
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


def edgeCost (A : Pattern r I E) (i : E) :=
  Paths.price (paths A) (fun j => {A j i})

theorem edge_reference (w : Fin r → Law V) (G : (Fin r → V) → Prop) (A : Pattern r I E) (i : E) :
    (Paths.prior w).mass (fun z => G (fun j => z j (A j i))) = Paths.density w G := by
  let f (j : Fin r) (v : I → V) := v (A j i)
  have e : (fun j => (block (fun _ : I => w j)).map (f j)) = w := by
    funext j
    apply same_law
    intro x
    rw [← Law.mass_single,Law.mass_map]
    have z := onSet_prob (fun _ => w j) {A j i} (fun _ => x)
    unfold onSet at z
    simpa [f] using z
  exact (coarse_density (fun j => block (fun _ : I => w j)) f G).trans (by rw [e])

theorem edge_charge (g : AcceptsBudget A w P W σ) (i : E) (G : (Fin r → V) → Prop) :
    P^edgeCost A i * σ.mass (fun z => G (fun j => z j (A j i))) ≤ W⁻¹ * Paths.density w G := by
  rw [← edge_reference w G A i]
  refine event_compare σ (Paths.prior w) (fun j => {A j i}) (g _) _ ?_
  intro x y h
  have t : (fun j => y j (A j i)) = (fun j => x j (A j i)) :=
    funext fun j => h j _ (mem_singleton_self _)
  rw [t]
end FormalResearch.Discrete.Paths.Fan
