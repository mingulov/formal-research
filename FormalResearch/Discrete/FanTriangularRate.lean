import FormalResearch.Discrete.FanTriangularUniform

/-!
# Uniform upper bounds on signed scores

Every perturbation is controlled by one coefficient norm
and an edit rate depending only on the cutoff and density.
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


def scoreRate (m : ℕ) (P : ℝ) := ∑ i : Mobile m P, editRate i.val P

theorem scoreRate_nn (m : ℕ) (hp : 0 < P) : 0 ≤ scoreRate m P :=
  sum_nonneg fun i _ => (rate_positive (mobile_spec i).2.1 hp).le

theorem score_estimate (v : Mobile m P → ℝ)
    (w : Fin 2 → Law X) (G : (Fin 2 → X) → Prop)
    (g : ∀ i : Mobile m P, |logTariff i.val p R - logTariff i.val w G| ≤ editRate i.val P * c) :
    |logScore v p R - logScore v w G| ≤ scoreSize v * (scoreRate m P * c) := by
  unfold logScore scoreRate
  rw [← sum_sub_distrib,sum_mul,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (scoreSize_single v i) (g i) (abs_nonneg _) (scoreSize_nn v)

theorem score_switch_upper [Nonempty V] (v : Mobile m P → ℝ)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density (uniformPair V) R = P)
    (s : SwitchBudget k R R') :
    |logScore v (uniformPair V) R - logScore v (uniformPair V) R'| ≤
      2 * scoreRate m P * scoreSize v * k / (Fintype.card V:ℝ)^2 := by
  refine (score_estimate v (uniformPair V) R' (c:=2*k / (Fintype.card V:ℝ)^2) ?_).trans_eq (by ring)
  intro i
  exact (multiple_switch_upper (mobile_spec i).2.1 hp pl e s).trans_eq (by ring)
end FormalResearch.Discrete.Paths.Fan
