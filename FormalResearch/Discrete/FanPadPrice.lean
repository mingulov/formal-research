import FormalResearch.Discrete.FanPadDistance

/-!
# Comparing prices on different alphabet sizes

The bound depends only on the relative width of the padding,
not on where the occupied frame cells are placed.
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


theorem framed_tariff [Nonempty X] (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (h : ExactFrame M P) (e : Paths.density (uniformPair X) H₁ = P) :
    |logTariff d (uniformPair (X ⊕ Y)) (framed M H₁) - logTariff d (uniformPair X) H₁| ≤
      editRate d P * (2*((Fintype.card Y:ℝ) / Fintype.card (X ⊕ Y))) := by
  let w := uniformPair (Coupled X Y)
  let f := fun _ : Fin 2 => (oldLetter : Coupled X Y → X)
  let g := fun _ : Fin 2 => (Prod.fst : Coupled X Y → X ⊕ Y)
  have a : (fun j => (w j).map (f j)) = uniformPair X := funext fun _ => coupled_old X Y
  have b : (fun j => (w j).map (g j)) = uniformPair (X ⊕ Y) := funext fun _ => coupled_new X Y
  have l := framed_density h e
  have z : Paths.density w (fun x => H₁ (act f x)) = P := by
    rw [coarse_density,a,e]
  have u : Paths.density w (fun x => framed M H₁ (act g x)) = P := by
    rw [coarse_density,b,l]
  have v := tariff_edit hd hp pl z u
  rw [tariff_clones _ _ _ (by rw [a,e]; exact hp),
    tariff_clones _ _ _ (by rw [b,l]; exact hp),a,b,abs_sub_comm] at v
  exact v.trans (mul_le_mul_of_nonneg_left (coupled_error H₁ M) (rate_positive hd hp).le)
end FormalResearch.Discrete.Paths.Fan
