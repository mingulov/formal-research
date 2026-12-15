import FormalResearch.Discrete.FanFlipChord

/-!
# Room for two positive filler rows

The high mass is fixed by the unit target. Give the unused rows
respectively a full low neighborhood and just one of its slots.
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


theorem density_room (hd : 2 ≤ d) (hp : 0 < P) (r : FlipWindow d P q) :
    let a := unitTop d P q
    0 < a ∧ a+P*(P*q) < P ∧ P < a+(1-a)*(P*q) := by
  obtain ⟨n,l,t,u⟩ := r
  have z : q^(d-1)*q = q^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  unfold unitTop
  constructor
  · exact mul_pos hp (sub_pos.mpr (pow_lt_one₀ n.le l (by omega)))
  rw [← z]
  constructor
  · linarith only [mul_lt_mul_of_pos_left t (mul_pos hp n)]
  linarith only [mul_lt_mul_of_pos_left u (mul_pos hp n)]

def splitTiny (P b a u : ℝ) := (a+(1-a)*b-P)/(b-u)

def FlipRoom (P b a τ u : ℝ) :=
  MarginRoom P a τ ∧ 0 < splitTiny P b a u ∧ splitTiny P b a u < 1-a-P-2*τ

theorem flip_fill (hp : 0 < P) (an : 0 < a) (tn : 0 < τ) (s : SlotRoom b u)
    (l : a+P*b+u+2*τ < P) (h : P < a+(1-a)*b) :
    FlipRoom P b a τ u := by
  obtain ⟨n,g,f⟩ := s
  have v : 0 < b-u := by linarith only [n,g]
  have z : 0 < splitTiny P b a u := div_pos (sub_pos.mpr h) v
  have w : splitTiny P b a u < 1-a-P-2*τ := by
    rw [splitTiny,div_lt_iff₀ v]
    linarith only [l,mul_lt_mul_of_pos_left (show b-u < 1 by linarith only [n,f]) tn,mul_pos hp n,mul_pos an n]
  exact ⟨⟨hp,an,tn,by linarith only [z,w]⟩,z,w⟩

def exactHigh (d : ℕ) (P q τ u : ℝ) :=
  unitTop d P q - 2*τ*escapeWeight d P q u

theorem spread_exact (d : ℕ) (hp : 0 < P) (q τ u : ℝ) :
    spreadOffer d P q (exactHigh d P q τ u) τ u = 1 := by
  rw [spreadOffer,exactHigh,unitTop]
  field_simp
  ring
end FormalResearch.Discrete.Paths.Fan
