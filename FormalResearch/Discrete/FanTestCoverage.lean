import FormalResearch.Discrete.FanTestMatching

/-!
# Parity controls coverage of the critical pairs

An even tag avoiding all marker columns is determined by one
bit. Two trade columns from opposite classes can always be
covered by such a row on one table, but not on the other.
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


theorem quiet_equal {x : EvenTag I} (h : a₁ ≠ a₂) (t : quietTag a₁ a₂ x) :
    x.val a₁ = x.val a₂ := by
  have y : ∑ i ∈ ({a₁,a₂} : Finset I), x.val i = ∑ i, x.val i := by
    refine sum_subset (subset_univ _) ?_
    intro i _ z
    exact t i (by simpa [inTrade] using z)
  rw [sum_pair h,x.property] at y
  exact add_right_cancel (y.trans (CharTwo.add_self_eq_zero _).symm)

theorem no_quiet_pair {x : EvenTag I} (h : a₁ ≠ a₂) (t : quietTag a₁ a₂ x)
    (e : Even (Fintype.card I)) (i : I) :
    ¬(tagRow a₁ a₂ 0 i x (.inr (a₁,zeroTag I)) ∧ tagRow a₁ a₂ 0 i x (.inr (a₂,oneTag e))) := by
  have y := quiet_equal h t
  simp [tagRow,inTrade,zeroTag,oneTag,y]
  intro j; simp [j]

theorem parity_hit (e : Even (Fintype.card I)) (a : I) (y z : EvenTag I) :
    ∃ i, z.val i + y.val i = (if i=a then 1 else 0) := by
  by_contra! h
  have v (i : I) :
      z.val i + y.val i + (if i=a then (1:ZMod 2) else 0) = 1 := by
    have d := h i
    by_cases b : i = a
    · simp [b] at d ⊢
      exact (bit_options _).resolve_right d
    simp [b] at d ⊢
    exact (bit_options _).resolve_left d
  have p := sum_congr (s₁:=univ) rfl (fun i _ => v i)
  have f : (∑ _ : I, (1:ZMod 2)) = 0 := (oneTag e).property
  rw [sum_add_distrib,sum_add_distrib,z.property,y.property,f] at p
  simp at p

theorem yes_quiet_pair (h : a₁ ≠ a₂) (e : Even (Fintype.card I)) (y z : EvenTag I) :
    ∃ (i : I) (x : EvenTag I), quietTag a₁ a₂ x ∧
      tagRow a₁ a₂ 1 i x (.inr (a₁,y)) ∧ tagRow a₁ a₂ 1 i x (.inr (a₂,z)) := by
  obtain ⟨i,j⟩ := parity_hit e a₁ y z
  refine ⟨i,pairTag a₁ a₂ (z.val i),?_,?_,?_⟩
  · intro l b
    simp [inTrade] at b
    simp [pairTag,b.1,b.2]
  · simpa [tagRow,inTrade,pairTag,h] using j
  simp [tagRow,inTrade,pairTag,h.symm,CharTwo.add_self_eq_zero]
end FormalResearch.Discrete.Paths.Fan
