import FormalResearch.Discrete.FanSwitchSlope

/-!
# The sensitivity lower bound is stable under uniform approximation

The score may depend on the entire matrix. It only needs bounded
additive error on the prescribed density slice.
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


theorem robust_switch {P : ℚ} (hd : 2 ≤ d) (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1)
    (f : ¬FullMixed d P) :
    ∃ (N : ℕ) (_ : NeZero N) (c : ℝ), 0 < c ∧
      ∀ m : ℕ, ∀ [NeZero m], let p := fun _ : Fin 2 => uniform (Fin (N*m))
      ∀ n k : ℕ, N*m ≤ n → 0 < k → k ≤ n^2 →
      ∀ F : ((Fin 2 → Fin (N*m)) → Prop) → ℝ,
      (∀ R, Paths.density p R = (P:ℝ) → |F R - logTariff d p R| ≤ c) →
      ∃ R S, SwitchBudget k R S ∧ ActiveLetters p R ∧ Paths.density p R = P ∧
        c*k/(n:ℝ)^2 ≤ F R - F S := by
  obtain ⟨q,r⟩ := flip_window hd hp pl f
  obtain ⟨u,τ,s,g,h⟩ := flip_parameters hd hp pl r
  obtain ⟨X,_,_,a,b⟩ := clone_pair (exact_six_rational g s)
  have w := flip_log_gap hd hp pl (flip_at hd pl f r s g h)
  refine ⟨Fintype.card X,inferInstance,_,div_pos w (by norm_num : (0:ℝ)<4),?_⟩
  intro m _ p n k j l t F v
  obtain ⟨x,e⟩ := clone_repeat a b m
  exact flip_slope l t (by rwa [Fintype.card_fin]) F hp g s e w v
end FormalResearch.Discrete.Paths.Fan
