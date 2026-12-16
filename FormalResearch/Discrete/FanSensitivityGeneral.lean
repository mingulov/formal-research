import FormalResearch.Discrete.FanSensitivityEdit

/-!
# Stability of all atomic path budgets at equal density

The edit cost uses the actual prior and the path weight of each
edge. Parallel copies are counted as supplied.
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


theorem edit_retention [Fintype E] (hp : 0 < P) (e : Paths.density w G = P)
    (e' : Paths.density w G' = P) :
    instanceRetention A w G - instanceRetention A w G' ≤
      editCharge A P * Paths.density w (fun z => G z ∧ ¬G' z) := by
  rw [sub_le_iff_le_add]
  apply csSup_le (show (inverseOffers A w G).Nonempty from ⟨0,Or.inl rfl⟩)
  intro x hx
  rcases hx with rfl|⟨n,σ,u,g⟩
  · have j : 0 ≤ editCharge A P := sum_nonneg fun _ _ => by positivity
    exact add_nonneg (mul_nonneg j (Law.mass_nonneg _ _)) (inverse_price_bound _ _ _).1
  rw [e] at g
  have t : AcceptsBudget A w P x σ := g
  linarith only [lost_edge_mass (G':=G') hp n u t,retain_fits n e' t]

theorem edit_distance [Fintype E] (hp : 0 < P) (e : Paths.density w G = P)
    (e' : Paths.density w G' = P) :
    |instanceRetention A w G - instanceRetention A w G'| ≤
      editCharge A P * Paths.density w (fun z => G z ∧ ¬G' z) := by
  have y : Paths.density w (fun z => G z ∧ ¬G' z) =
      Paths.density w (fun z => G' z ∧ ¬G z) := by
    have r : Paths.density w (fun z => G z ∧ ¬G' z) + Paths.density w G' =
        Paths.density w (fun z => G' z ∧ ¬G z) + Paths.density w G := by
      unfold Paths.density Law.mass
      rw [← Law.av_add,← Law.av_add]
      apply Law.av_congr
      intro z _
      split_ifs <;> first | rfl | linarith | tauto
    rwa [e,e',add_left_inj] at r
  exact abs_sub_le_iff.mpr ⟨edit_retention hp e e',y.symm ▸ edit_retention hp e' e⟩
end FormalResearch.Discrete.Paths.Fan
