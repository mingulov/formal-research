import FormalResearch.Discrete.FanTestCredit

/-!
# Rates for the core, high and filler rows

At common singleton pins both core and high spend at most
half their row budgets. Outside pins cost the core nothing.
Fillers used for density do not enter the plan.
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



variable [DecidableEq X] {Ω Λ : Finset X} {ξ₀ : Law (X → TestLetter I)}
variable {pick : (X → TestLetter I) → TestLetter I}
variable {extra : TestLetter I → Law (X → TestLetter I)}

def tagRate (a b : I) (Ω : Finset X) (f : (X → TestLetter I) → TestLetter I)
    (T : TestLetter I → Law (X → TestLetter I)) :=
  awardRate Ω (tagLater a b) (1/3) (twoTable a b 1)
    (inCommon a b) (exemptType a b) (grant f) T

theorem tag_rate_cap (h : a₁ ≠ a₂) (d : tagPicks a₁ a₂ Ω pick)
    (z : tagExtra a₁ a₂ Ω extra) (s : Λ ⊆ Ω) (x : X → TestLetter I) (i : TestLetter I) :
    tagRate a₁ a₂ Ω pick extra Λ x i ≤ leafPrior (tagLater a₁ a₂) Λ x :=
  award_cap (by norm_num : (0:ℝ) < 1/3) (tag_valid d) (test_size h 1) s x
    (fun j t => z.2.2.1 j t _ s x) i

theorem tag_rate_zero (d : tagPicks a₁ a₂ Ω pick)
    (Λ : Finset X) (x : X → TestLetter I) {i : Fin 6} (v : i=2 ∨ i=3) :
    tagRate a₁ a₂ Ω pick extra Λ x (.inl i) = 0 := by
  have t : i ≠ 0 := by rcases v with rfl|rfl <;> decide
  apply award_ignored (show ¬exemptType a₁ a₂ (.inl i) from t)
  intro y f
  unfold awardSet at f
  split at f
  next b =>
    have u := (d y b).1
    rcases f with f|f
    · rcases v with rfl|rfl <;> simp at f
    rw [← f] at u
    rcases v with rfl|rfl <;> simp [directType] at u
  next b =>
    exact b (fun j r => test_plain a₁ a₂ i t _ (f j r))

theorem tag_core_miss (d : tagPicks a₁ a₂ Ω pick) (s : Λ ⊆ Ω) (x : X → TestLetter I)
    (n : ¬acceptsPin (inCommon a₁ a₂) Λ x) :
    tagRate a₁ a₂ Ω pick extra Λ x (.inl 1) = 0 :=
  slab_miss (tag_valid d) (show ¬exemptType a₁ a₂ (.inl 1) by simp [exemptType]) s x n

theorem tag_rates_half (h : a₁ ≠ a₂) (w : Ω.card = 2)
    (d : tagPicks a₁ a₂ Ω pick) (z : tagExtra a₁ a₂ Ω extra)
    (s : Λ ⊆ Ω) (l : Λ.card = 1) (x : X → TestLetter I)
    (t : acceptsPin (inCommon a₁ a₂) Λ x) :
    tagRate a₁ a₂ Ω pick extra Λ x (.inl 0) ≤ leafPrior (tagLater a₁ a₂) Λ x * (1/2) ∧
    tagRate a₁ a₂ Ω pick extra Λ x (.inl 1) ≤ leafPrior (tagLater a₁ a₂) Λ x * (1/2) := by
  constructor
  · have u := z.1 Λ s x
    have e : exemptType a₁ a₂ (.inl 0) := rfl
    simp only [tagRate,awardRate,awardShare,awardPlan,if_pos e,one_mul]
    norm_num [permits,w,l,t] at u ⊢
    linarith
  have u := award_charge (β:=tagLater a₁ a₂) (X₀:=extra) (by norm_num : (0:ℝ) < 1/3)
    (tag_valid d) (show ¬exemptType a₁ a₂ (.inl 1) by simp [exemptType]) s x
  have b : (tagLater a₁ a₂).mass (twoTable a₁ a₂ 1 (.inl 1)) = 1/6 := later_common h
  refine u.trans ?_
  rw [b,w,l]
  norm_num
  linarith
end FormalResearch.Discrete.Paths.Fan
