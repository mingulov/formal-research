import FormalResearch.Discrete.FanTestTally

/-!
# A center or an exit bill

Two vectors, accepted mass and outside expenditure,
are invariant under changing parity and in the rational field.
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


def tagDegree (a b : I) (δ : ZMod 2) (x : TestLetter I) :=
  (tagLater a b).mass (twoTable a b δ x)

def tagCost (a b : I) (δ : ZMod 2) (x : TestLetter I) :=
  if exemptType a b x then (1:ℝ)
  else exitFraction (tagLater a b) (twoTable a b δ x) (inCommon a b) (1/3) 2

theorem tag_invariant (l : 2 < Fintype.card I) (a b : I) :
    tagDegree a b 0 = tagDegree a b 1 ∧ tagCost a b 0 = tagCost a b 1 := by
  constructor <;> funext x
  · exact (same_test_row l a b x).1
  obtain ⟨u,v⟩ := same_test_row l a b x
  dsimp only at u v
  unfold tagCost exitFraction
  rw [u,v]

theorem tag_rational (a b : I) (δ : ZMod 2) (x : TestLetter I) :
    tagDegree a b δ x ∈ tagField ∧ tagCost a b δ x ∈ tagField := by
  have t := mass_inField (later_rational a b)
  refine ⟨t _,?_⟩
  unfold tagCost
  split
  · exact tagField.one_mem
  exact tagField.div_mem (tagField.sub_mem (tagField.pow_mem (t _) _) (tagField.pow_mem (t _) _))
    (tagField.pow_mem (tagField.div_mem tagField.one_mem (ofNat_mem _ _)) _)

theorem tally_field {g : TestLetter I → ℝ} (h : ∀ i, g i ∈ tagField) : testTally g ∈ tagField :=
  tagField.add_mem (tagField.add_mem (h _) (h _)) (sum_mem fun _ _ => h _)

omit [DecidableEq I] in
theorem test_plain (a₁ a₂ : I) (i : Fin 6) (n : i ≠ 0) :
    ∀ y, plainRow a₁ a₂ i y → inCommon a₁ a₂ y := by
  intro y f
  fin_cases i <;> simp [plainRow] at n f
  · exact f
  · subst y; exact Or.inl rfl
  · rcases f with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  · exact f.1
  exact f.1

theorem test_size (h : a₁ ≠ a₂) (δ : ZMod 2) (x : TestLetter I)
    (n : ¬exemptType a₁ a₂ x) : tagDegree a₁ a₂ δ x ≤ 1/3 := by
  rcases x with i|⟨j,t⟩
  · refine (Law.mass_le _ (test_plain a₁ a₂ i n)).trans ?_
    rw [later_common h]
    norm_num
  exact quiet_degree h j t (not_not.mp n)

theorem cost_bounds (h : a₁ ≠ a₂) (δ : ZMod 2) (x : TestLetter I) :
    0 ≤ tagCost a₁ a₂ δ x ∧ tagCost a₁ a₂ δ x ≤ 1 := by
  unfold tagCost
  split
  · norm_num
  next v =>
    have t := test_size h δ x v
    unfold tagDegree at t
    unfold exitFraction
    constructor
    · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (Law.mass_nonneg _ _)
        (Law.mass_le _ fun _ f => f.1) _)) (by norm_num)
    rw [div_le_one (by norm_num : (0:ℝ) < (1/3)^2)]
    exact (sub_le_self _ (sq_nonneg _)).trans (pow_le_pow_left₀ (Law.mass_nonneg _ _) t _)
end FormalResearch.Discrete.Paths.Fan
