import FormalResearch.Discrete.FanTriangularUnit

/-!
# Vanishing log prices below the test degree

The exceptional letters have positive masses. Nevertheless
one common two-row plan pays for either endpoint.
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


theorem unit_log_zero (h : Atomic (starCopies 1 d) p R 1) : logTariff d p R = 0 := by
  have z : starMass d p R = 1 := le_antisymm (inverse_price_bound _ _ _).2
    (inverse_feasible zero_lt_one (by rwa [inv_one]))
  rw [logTariff,z,log_one,neg_zero]

theorem two_rows_zero (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (b₀ : ¬FullMixed d P) (n : 0 < q) (l : q < 1)
    (s : SlotRoom (P*q) u)
    (x₀ : G₆ 0 = fun _ => True) (x₁ : G₆ 1 = commonSix)
    (y₀ : unitTop d P q ≤ η₆.p 0) (y₁ : P ≤ η₆.p 1)
    (e : Paths.density (sides η₆ (lateSix s)) (predicateSix G₆) = P) :
    logTariff d (sides η₆ (lateSix s)) (predicateSix G₆) = 0 := by
  have g : ∀ {I : Type} [Fintype I] [DecidableEq I] {J : Finset I}, J.card = d →
      Prepaid (lateSix s) G₆ J P 1 η₆.p := by
    intro I _ _ J h
    subst d
    exact prepaid_two_rows hd hp pl b₀ n l s x₀ x₁ y₀ y₁
  apply unit_log_zero
  have t := star_prepaid (one_copy (by omega : 0 < d)) hp pl zero_lt_one e (g (copies_active _ _))
  rwa [inv_one] at t

theorem unitTop_mono (hp : 0 < P) (n : 0 < q) (l : q < 1) (k : t ≤ d) :
    unitTop t P q ≤ unitTop d P q :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_of_le_one n.le l.le k) _) hp.le
end FormalResearch.Discrete.Paths.Fan
