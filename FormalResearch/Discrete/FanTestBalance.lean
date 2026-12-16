import FormalResearch.Discrete.FanTestExpenses

/-!
# Balancing both scalar constraints

First use the universal row to make the outside bill
exact. Then interpolate between two fillers that use only
common letters and do not enter this bill.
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


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}


def tagHigh (a b : I) := 1/4 - tokenSize I * testTally (tagCost a b 0)

def tagCore (I : Type) [Fintype I] [DecidableEq I] := 1/3 - tokenSize I

def tagReserve (a b : I) := 1 - tagHigh a b - tagCore I - tokenSize I * testCount I

def tagSpare (a b : I) :=
  1/3 - tagHigh a b - tagCore I * (1/6) - tokenSize I * testTally (tagDegree a b 0)

def tagWide (a b : I) := (tagSpare a b - tagReserve a b * (1/48))/(1/6 - markerSize I - 1/48)

theorem tally_bounds {g : TestLetter I → ℝ} (n : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    0 ≤ tokenSize I * testTally g ∧ tokenSize I * testTally g ≤ 1/1000 := by
  obtain ⟨p,_,u⟩ := token_bounds I
  constructor
  · exact mul_nonneg p.le (add_nonneg (add_nonneg (n _).1 (n _).1)
      (sum_nonneg fun _ _ => (n _).1))
  refine le_trans ?_ u
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (n _).2 (n _).2)
    (sum_le_sum fun _ _ => (n _).2)) p.le

theorem high_bounds (h : a₁ ≠ a₂) : 249/1000 ≤ tagHigh a₁ a₂ ∧ tagHigh a₁ a₂ ≤ 1/4 := by
  unfold tagHigh
  obtain ⟨p,u⟩ := tally_bounds (cost_bounds h 0)
  constructor <;> linarith

theorem core_bounds (I : Type) [Fintype I] [DecidableEq I] :
    33/100 ≤ tagCore I ∧ tagCore I < 1/3 := by
  unfold tagCore
  obtain ⟨p,u,_⟩ := token_bounds I
  constructor <;> linarith

theorem wide_bounds (h : a₁ ≠ a₂) :
    0 ≤ tagWide a₁ a₂ ∧ tagWide a₁ a₂ ≤ tagReserve a₁ a₂ := by
  obtain ⟨m,n⟩ := high_bounds h
  obtain ⟨t,u⟩ := core_bounds I
  obtain ⟨p,q⟩ := tally_bounds (g:=tagDegree a₁ a₂ 0) fun i =>
    ⟨Law.mass_nonneg _ _,Law.mass_one _ _⟩
  have l := (token_bounds I).2.2
  have g := mul_nonneg (token_bounds I).1.le (show 0 ≤ testCount I by linarith [count_ge I])
  have b : 2/5 ≤ tagReserve a₁ a₂ := by unfold tagReserve; linarith
  have c : tagReserve a₁ a₂ ≤ 1/2 := by unfold tagReserve; linarith
  have v := (marker_bounds I).2.1
  unfold tagWide tagSpare
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  rw [div_le_iff₀ (by linarith : 0 < 1/6 - markerSize I - 1/48)]
  linarith [mul_le_mul b (show 5/48 ≤ 1/6 - markerSize I - 1/48 by linarith)
    (by norm_num) (by linarith)]
end FormalResearch.Discrete.Paths.Fan
