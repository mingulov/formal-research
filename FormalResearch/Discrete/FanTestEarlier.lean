import FormalResearch.Discrete.FanTestBalance

/-!
# Explicit earlier law with block-flat weights

All weights are nonnegative, normalized and rational,
so both prior laws can be lifted to one common uniform size.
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


def tagEarlier (h : a₁ ≠ a₂) : Law (TestLetter I) where
  p := taggedWeights I (tagHigh a₁ a₂) (tagCore I) (tagReserve a₁ a₂ - tagWide a₁ a₂)
    (tagWide a₁ a₂) (tokenSize I)
  nn := by
    have z := (token_bounds I).1.le
    rintro (i|⟨j,x⟩)
    · fin_cases i
      · exact le_trans (by norm_num) (high_bounds h).1
      · exact le_trans (by norm_num) (core_bounds I).1
      · exact sub_nonneg.mpr (wide_bounds h).2
      · exact (wide_bounds h).1
      · exact z
      exact z
    exact z
  total := by
    have u := tagged_total (I:=I) (fun _ => 1) (tagHigh a₁ a₂) (tagCore I)
      (tagReserve a₁ a₂ - tagWide a₁ a₂) (tagWide a₁ a₂) (tokenSize I)
    simp only [mul_one] at u
    rw [u,← testCount]
    unfold tagReserve
    ring

theorem earlier_flat (h : a₁ ≠ a₂) : FlatTags (tagEarlier h) := fun _ _ _ => rfl

theorem earlier_rational (h : a₁ ≠ a₂) : RationalLaw (tagEarlier h) := by
  let Q := tagField
  have t := token_field I
  have p : (1/3:ℝ) ∈ Q := Q.div_mem Q.one_mem (ofNat_mem _ _)
  have f : (1/48:ℝ) ∈ Q := Q.div_mem Q.one_mem (ofNat_mem _ _)
  have s : (1/6:ℝ) ∈ Q := Q.div_mem Q.one_mem (ofNat_mem _ _)
  have u : tagHigh a₁ a₂ ∈ Q := Q.sub_mem (Q.div_mem Q.one_mem (ofNat_mem _ _))
    (Q.mul_mem t (tally_field fun i => (tag_rational a₁ a₂ 0 i).2))
  have v : tagCore I ∈ Q := Q.sub_mem p t
  have w : tagReserve a₁ a₂ ∈ Q :=
    Q.sub_mem (Q.sub_mem (Q.sub_mem Q.one_mem u) v) (Q.mul_mem t (count_field I))
  have y : tagSpare a₁ a₂ ∈ Q :=
    Q.sub_mem (Q.sub_mem (Q.sub_mem p u) (Q.mul_mem v s))
      (Q.mul_mem t (tally_field fun i => (tag_rational a₁ a₂ 0 i).1))
  have z : tagWide a₁ a₂ ∈ Q := Q.div_mem (Q.sub_mem y (Q.mul_mem w f))
    (Q.sub_mem (Q.sub_mem s (marker_field I)) f)
  rintro (i|⟨j,x⟩)
  · exact inTagField.mp (test_six_field u v (Q.sub_mem w z) z t t i)
  exact inTagField.mp t

theorem tag_sum (h : a₁ ≠ a₂) (g : TestLetter I → ℝ) :
    ∑ i, (tagEarlier h).p i * g i =
      tagHigh a₁ a₂ * g (.inl 0) + tagCore I * g (.inl 1) +
      (tagReserve a₁ a₂ - tagWide a₁ a₂) * g (.inl 2) + tagWide a₁ a₂ * g (.inl 3) +
      tokenSize I * testTally g := tagged_total g _ _ _ _ _
end FormalResearch.Discrete.Paths.Fan
