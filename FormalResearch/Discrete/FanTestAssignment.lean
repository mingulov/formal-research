import FormalResearch.Discrete.FanTestPrepaid

/-!
# Assign one complementary share to each common pair

The core row falls short by one token. A single compatible
auxiliary or quiet row supplies this same amount, pointwise.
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

def tagPicks (a b : I) (Ω : Finset X) (f : (X → TestLetter I) → TestLetter I) :=
  ∀ x, acceptsPin (inCommon a b) Ω x →
    directType a b (f x) ∧ acceptsPin (twoTable a b 1 (f x)) Ω x

def grant (f : (X → TestLetter I) → TestLetter I) (i : TestLetter I) (x : X → TestLetter I) :=
  i = .inl 1 ∨ i = f x

omit [Fintype X] [DecidableEq X] in
theorem tag_picks (h : a₁ ≠ a₂) (e : Even (Fintype.card I)) (w : Ω.card = 2) :
    ∃ f, tagPicks a₁ a₂ Ω f := by
  obtain ⟨i,j,_,g⟩ := card_eq_two.mp w
  have t : ∀ x : X → TestLetter I, ∃ u,
      acceptsPin (inCommon a₁ a₂) Ω x →
      directType a₁ a₂ u ∧ acceptsPin (twoTable a₁ a₂ 1 u) Ω x := by
    intro x
    by_cases v : acceptsPin (inCommon a₁ a₂) Ω x
    · obtain ⟨u,n,s,t⟩ := topup_pair h e (v i (by simp [g])) (v j (by simp [g]))
      exact ⟨u,fun _ => ⟨n,by simp [acceptsPin,g,s,t]⟩⟩
    exact ⟨.inl 0,fun c => False.elim (v c)⟩
  choose f j using t
  exact ⟨f,j⟩

theorem direct_fact (h : a₁ ≠ a₂) {i : TestLetter I} (d : directType a₁ a₂ i) :
    ¬exemptType a₁ a₂ i ∧ i ≠ .inl 1 ∧ (tagEarlier h).p i = tokenSize I := by
  rcases i with i|⟨j,y⟩
  · rcases d with rfl|rfl <;> exact ⟨by simp [exemptType],by simp,rfl⟩
  exact ⟨not_not.mpr d,by simp,rfl⟩

omit [Fintype X] [DecidableEq X] in
theorem tag_valid (h : tagPicks a₁ a₂ Ω pick) :
    AwardValid Ω (twoTable a₁ a₂ 1) (inCommon a₁ a₂) (exemptType a₁ a₂) (grant pick) := by
  intro i _ x a u
  rcases u with rfl|rfl
  · exact a
  exact (h x a).2

omit [Fintype X] [DecidableEq X] in
theorem tag_value (h : a₁ ≠ a₂) (d : tagPicks a₁ a₂ Ω pick) :
    AwardValue Ω (tagEarlier h) (inCommon a₁ a₂) (exemptType a₁ a₂) (grant pick) (1/3) := by
  intro x v
  obtain ⟨n,w,y⟩ := direct_fact h (d x v).1
  rw [← sum_subset (subset_univ ({.inl 1,pick x} : Finset (TestLetter I))) (by
    intro i _ z
    rw [if_neg (by simpa [grant] using z : ¬ grant pick i x),mul_zero]),sum_pair w.symm]
  simp only [if_neg n,if_pos (show grant pick (.inl 1) x from Or.inl rfl),
    if_pos (show grant pick (pick x) x from Or.inr rfl),mul_one,
    if_neg (show ¬exemptType a₁ a₂ (.inl 1) from by simp [exemptType]),y]
  change 1/3 - tokenSize I + tokenSize I = 1/3
  ring
end FormalResearch.Discrete.Paths.Fan
