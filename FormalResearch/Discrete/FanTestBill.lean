import FormalResearch.Discrete.FanTestMiss

/-!
# Accounting for all noncommon words

Designate exempt rows paid by the earlier pin alone and
charge only mixed outside words on the other rows.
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


variable {F₀ : V → Prop} {G₀ : V → V → Prop} {v₁ v₂ : V} {α₁ β₁ : Law V} {w₁ : I → V}


def exitFraction (β : Law V) (G F : V → Prop) (P : ℝ) (d : ℕ) :=
  ((β.mass G)^d - (β.mass (fun y => G y ∧ F y))^d)/P^d

def outsideBill (α β : Law V) (G : V → V → Prop) (F E : V → Prop) (P : ℝ) (d : ℕ) :=
  ∑ x, α.p x * (if E x then (1:ℝ) else exitFraction β (G x) F P d)

def billed (G : V → V → Prop) (F E : V → Prop) (i : I) (J : Finset I)
    (v : V) (z : Assignment 2 I V) :=
  if E v then z 1 i = v else z 1 i = v ∧ escapes J (G v) F (z 0)

theorem billed_sum (r : Rectangle D {i} J) (hp : 0 < P) (e : Paths.density p R = P)
    (w : ∀ T z, Paths.density p R ^ Paths.price (paths D) T * ν.mass (pin T z) ≤
      1*(Paths.prior p).mass (pin T z)) (G : V → V → Prop) (F E : V → Prop) :
    P * ν.mass (fun z => ∃ v, billed G F E i J v z) ≤
      outsideBill (p 1) (p 0) G F E P J.card := by
  refine (mul_le_mul_of_nonneg_left (supported_union _ _ (billed G F E i J)
    (fun _ _ h => h)) hp.le).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  obtain ⟨a,_,b⟩ := three_costs r e w v v (G v) F
  unfold billed
  by_cases h : E v
  · simp only [if_pos h,mul_one]
    simpa using a
  simp only [if_neg h,exitFraction,← mul_div_assoc]
  rw [le_div_iff₀ (pow_pos hp _)]
  rw [one_mul,pow_succ] at b
  exact le_trans (le_of_eq (by ring)) b
end FormalResearch.Discrete.Paths.Fan
