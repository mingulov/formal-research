import FormalResearch.Discrete.FanTestInvariant

/-!
# Rational accounting for cloned alphabets

No cardinality estimate is needed to clone flat weights.
Work in the image of the rationals throughout.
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


def tagField : Subfield ℝ where
  toSubring := (Rat.castHom ℝ).range
  inv_mem' := by
    rintro z ⟨x,rfl⟩
    exact ⟨x⁻¹,map_inv₀ _ _⟩

theorem inTagField {x : ℝ} : x ∈ tagField ↔ ∃ z : ℚ, (z : ℝ) = x := by
  rfl

theorem mass_inField (h : RationalLaw β) (F : V → Prop) : β.mass F ∈ tagField := by
  unfold Law.mass Law.av
  apply sum_mem
  intro i _
  exact tagField.mul_mem (inTagField.mpr (h i)) (by
    dsimp
    split
    · exact tagField.one_mem
    exact tagField.zero_mem)

theorem test_six_field {v w x y z u : ℝ} (a : v ∈ tagField) (b : w ∈ tagField)
    (c : x ∈ tagField) (d : y ∈ tagField) (e : z ∈ tagField) (f : u ∈ tagField)
    (i : Fin 6) : sixWeights v w x y z u i ∈ tagField := by
  fin_cases i
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  exact f

omit [DecidableEq I] in
theorem marker_field (I : Type) [Fintype I] : markerSize I ∈ tagField :=
  tagField.div_mem tagField.one_mem (tagField.mul_mem (ofNat_mem _ _)
    (tagField.add_mem (natCast_mem _ _) tagField.one_mem))

omit [DecidableEq I] in
theorem slots_field (a b i : I) : tagSlots a b i ∈ tagField := by
  unfold tagSlots
  split
  · exact tagField.div_mem (marker_field I) (ofNat_mem _ _)
  exact marker_field I

theorem later_rational (a b : I) : RationalLaw (tagLater a b) := by
  rintro (i|⟨j,x⟩) <;> apply inTagField.mp
  · let Q := tagField
    have u := marker_field I
    exact test_six_field (Q.div_mem Q.one_mem (ofNat_mem _ _))
      (Q.sub_mem (Q.div_mem (ofNat_mem _ _) (ofNat_mem _ _)) u)
      (Q.sub_mem (Q.div_mem Q.one_mem (ofNat_mem _ _)) u)
      (Q.sub_mem (Q.add_mem (Q.div_mem Q.one_mem (ofNat_mem _ _))
        (Q.mul_mem (ofNat_mem _ _) u)) (sum_mem fun i _ => slots_field a b i))
      Q.zero_mem Q.zero_mem i
  exact tagField.div_mem (slots_field a b j) (natCast_mem _ _)
end FormalResearch.Discrete.Paths.Fan
