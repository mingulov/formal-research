import FormalResearch.Discrete.FanTestCoverage

/-!
# Designating an owner for each common pair

The auxiliary rows handle pairs missing one trade class.
All remaining common pairs use a quiet row in the positive
table. The negative table has a strictly missing pair.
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


def directType (a b : I) : TestLetter I → Prop
  | .inl h => h=4 ∨ h=5
  | .inr (_,x) => quietTag a b x

def exemptType (a b : I) : TestLetter I → Prop
  | .inl h => h=0
  | .inr (_,x) => ¬quietTag a b x

omit [DecidableEq I] in
theorem cluster_eq {x : TestLetter I} (h : cluster a₁ x) : ∃ y, x = .inr (a₁,y) := by
  rcases x with x|⟨j,y⟩
  · exact False.elim h
  exact ⟨y,by rw [show j = a₁ from h]⟩

theorem topup_pair (h : a₁ ≠ a₂) (e : Even (Fintype.card I)) {y z : TestLetter I}
    (j : inCommon a₁ a₂ y) (l : inCommon a₁ a₂ z) :
    ∃ x, directType a₁ a₂ x ∧ twoTable a₁ a₂ 1 x y ∧ twoTable a₁ a₂ 1 x z := by
  by_cases u : cluster a₁ y ∨ cluster a₁ z
  · by_cases v : cluster a₂ y ∨ cluster a₂ z
    · rcases u with r|r <;> rcases v with t|t
      · obtain ⟨y,rfl⟩ := cluster_eq r
        exact False.elim (h t)
      · obtain ⟨y,rfl⟩ := cluster_eq r
        obtain ⟨z,rfl⟩ := cluster_eq t
        obtain ⟨i,x,q,b,c⟩ := yes_quiet_pair h e y z
        exact ⟨.inr (i,x),q,b,c⟩
      · obtain ⟨y,rfl⟩ := cluster_eq t
        obtain ⟨z,rfl⟩ := cluster_eq r
        obtain ⟨i,x,q,b,c⟩ := yes_quiet_pair h e z y
        exact ⟨.inr (i,x),q,c,b⟩
      obtain ⟨z,rfl⟩ := cluster_eq r
      exact False.elim (h t)
    exact ⟨.inl 5,Or.inr rfl,⟨j,(not_or.mp v).1⟩,⟨l,(not_or.mp v).2⟩⟩
  exact ⟨.inl 4,Or.inl rfl,⟨j,(not_or.mp u).1⟩,⟨l,(not_or.mp u).2⟩⟩

theorem blocked_pair (h : a₁ ≠ a₂) (e : Even (Fintype.card I)) {x : TestLetter I}
    (z : ¬exemptType a₁ a₂ x)
    (u : twoTable a₁ a₂ 0 x (.inr (a₁,zeroTag I)))
    (v : twoTable a₁ a₂ 0 x (.inr (a₂,oneTag e))) : x = .inl 1 := by
  rcases x with i|⟨i,y⟩
  · fin_cases i <;> simp [exemptType,twoTable,plainRow,cluster] at z u v ⊢
  exact False.elim (no_quiet_pair h (not_not.mp z) e i ⟨u,v⟩)
end FormalResearch.Discrete.Paths.Fan
