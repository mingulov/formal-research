import FormalResearch.Discrete.FanTestClone

/-!
# The even parity code and its coordinate flips

Flipping a visible and an invisible coordinate preserves
parity. This supplies the indexed matchings on both sides.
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


abbrev EvenTag (I : Type) [Fintype I] := {x : I → ZMod 2 // ∑ i, x i = 0}

abbrev TestLetter (I : Type) [Fintype I] := Fin 6 ⊕ I × EvenTag I

def zeroTag (I : Type) [Fintype I] : EvenTag I := ⟨fun _ => 0,by simp⟩

def oneTag (e : Even (Fintype.card I)) : EvenTag I := ⟨fun _ => 1,by
  obtain ⟨m,h⟩ := e
  rw [sum_const,card_univ,h,add_smul,CharTwo.add_self_eq_zero]⟩

def pairTag (i j : I) (x : ZMod 2) : EvenTag I :=
  ⟨fun k => (if k=i then x else 0)+(if k=j then x else 0),
    by rw [sum_add_distrib]; simp [CharTwo.add_self_eq_zero]⟩

def tagFlip (i j : I) (x : EvenTag I) : EvenTag I :=
  ⟨fun k => x.val k+(pairTag i j 1).val k,by
    rw [sum_add_distrib,x.property,(pairTag i j 1).property,zero_add]⟩

theorem tag_twice (i j : I) : Function.Involutive (tagFlip i j) := by
  intro x
  apply Subtype.ext
  funext k
  simp only [tagFlip,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem flip_visible (x : EvenTag I) (h : i₁ ≠ i₂) :
    (tagFlip i₁ i₂ x).val i₁ = x.val i₁ + 1 := by simp [tagFlip,pairTag,h]

theorem flip_hidden (x : EvenTag I) (h : a₁ ≠ i₁) (k : a₁ ≠ i₂) :
    (tagFlip i₁ i₂ x).val a₁ = x.val a₁ := by simp [tagFlip,pairTag,h,k]

theorem tagPair_nonempty (I : Type) [Fintype I] : 0 < Fintype.card (EvenTag I) :=
  Fintype.card_pos_iff.mpr ⟨zeroTag I⟩

theorem bit_options (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
end FormalResearch.Discrete.Paths.Fan
