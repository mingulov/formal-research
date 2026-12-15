import FormalResearch.Discrete.FanTestFork

/-!
# Six fixed atoms and a list of flat tag blocks

Give each tag class a prescribed total mass. A simple
averaging formula removes that class from the calculation
whenever the event does not split its signs.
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


def flatWeights (v : Fin 6 → ℝ) (w : I → ℝ) : TestLetter I → ℝ
  | .inl i => v i
  | .inr (j,_) => w j / Fintype.card (EvenTag I)

theorem flat_sum (v : Fin 6 → ℝ) (w : I → ℝ) :
    ∑ y, flatWeights v w y = ∑ i, v i + ∑ j, w j := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have z : (0:ℝ) < Fintype.card (EvenTag I) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨zeroTag I⟩)
  simp [flatWeights,mul_div_cancel₀ _ z.ne']

def flatLaw (v : Fin 6 → ℝ) (w : I → ℝ) (n : ∀ i, 0 ≤ v i) (h : ∀ j, 0 ≤ w j)
    (e : ∑ i, v i + ∑ j, w j = 1) : Law (TestLetter I) :=
  ⟨flatWeights v w,by
    rintro (i|⟨j,x⟩)
    · exact n i
    exact div_nonneg (h j) (Nat.cast_nonneg _), (flat_sum v w).trans e⟩

theorem flatLaw_mass {v : Fin 6 → ℝ} {w : I → ℝ} {n : ∀ i, 0 ≤ v i} {h : ∀ j, 0 ≤ w j}
    {e : ∑ i, v i + ∑ j, w j = 1}
    (A : Fin 6 → Prop) (B : I → Prop) (T : TestLetter I → Prop)
    (a : ∀ i, T (.inl i) ↔ A i) (b : ∀ j x, T (.inr (j,x)) ↔ B j) :
    (flatLaw v w n h e).mass T =
      (∑ i, if A i then v i else 0) + (∑ j, if B j then w j else 0) := by
  rw [Law.mass,Law.av,Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp [a,flatLaw,flatWeights]
  apply sum_congr rfl
  intro j _
  have z : (0:ℝ) < Fintype.card (EvenTag I) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨zeroTag I⟩)
  by_cases r : B j
  · simp [b,r,flatLaw,flatWeights,mul_div_cancel₀ _
      z.ne']
  simp [b,r]
end FormalResearch.Discrete.Paths.Fan
