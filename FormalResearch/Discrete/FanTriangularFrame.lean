import FormalResearch.Discrete.FanTriangularLift

/-!
# Padding controls all normalized scores at once

On the coefficient sphere the error is bounded uniformly
in the signs and values of the coefficients.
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


variable {m : ℕ}


def ScoreWitness (n k : ℕ) (v : Mobile m P → ℝ) (c : ℝ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
    let p := uniformPair X
    Fintype.card X = n ∧ SwitchBudget k R S ∧ ActiveLetters p R ∧
      Paths.density p R = P ∧ c*k/(n:ℝ)^2 ≤ |logScore v p R - logScore v p S|

theorem framed_score [Nonempty X] (hp : 0 < P) (pl : P < 1)
    (h : ExactFrame M P) (e : Paths.density (uniformPair X) H₁ = P)
    {v : Mobile m P → ℝ} (f : scoreSize v = 1) :
    |logScore v (uniformPair (X ⊕ Y)) (framed M H₁) - logScore v (uniformPair X) H₁| ≤
      scoreRate m P * (2*((Fintype.card Y:ℝ) / Fintype.card (X ⊕ Y))) := by
  refine (score_estimate v (uniformPair X) H₁
    (c:=2*((Fintype.card Y:ℝ) / Fintype.card (X ⊕ Y))) ?_).trans_eq ?_
  · exact fun i => framed_tariff (mobile_spec i).2.1 hp pl h e
  rw [f,one_mul]

theorem score_transfer [Nonempty X] (hp : 0 < P) (pl : P < 1)
    (b : FeasibleCount n P) (g : Fintype.card (X ⊕ Y) = n)
    (l : 1 ≤ P * n) (z : scoreRate m P * (2*((Fintype.card Y:ℝ) / n)) ≤ c)
    {v : Mobile m P → ℝ} (f : scoreSize v = 1)
    (t : 0 ≤ c) (h : ScoreResponsive X n k v c) :
    ScoreWitness n k v c := by
  obtain ⟨R,_,_,_,e,_⟩ := h (logScore v (uniformPair X)) (fun _ _ => by simpa using t)
  obtain ⟨M,a⟩ := frame_exists hp pl (count_feasible e) (Y:=Y) (by rwa [g]) (by rwa [g])
  obtain ⟨A,B,w,u,x,j⟩ := h (fun R => logScore v (uniformPair (X ⊕ Y)) (framed M R)) (by
    intro Q q
    exact (framed_score hp pl a q f).trans (by rwa [g]))
  exact ⟨X ⊕ Y,inferInstance,inferInstance,_,_,g,framed_switches M w,framed_active a u,
    framed_density a x,j⟩
end FormalResearch.Discrete.Paths.Fan
