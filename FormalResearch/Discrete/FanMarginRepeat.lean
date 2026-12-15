import FormalResearch.Discrete.FanMarginUniform

/-!
# Canonical repetitions of a fixed star

The two parts use the same ambient index type. Only the left
summand is active on the earlier part and only the right summand
is active on the later part.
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


abbrev Copies (t d : ℕ) := Fin t ⊕ Fin t × Fin d

def starCopies (t d : ℕ) : Pattern 2 (Copies t d) (Fin t × Fin d) :=
  sides (fun x => Sum.inl x.1) Sum.inr

theorem copies_forest (t d : ℕ) : DisjointStars (starCopies t d) := by
  intro j
  apply card_le_one_iff.mpr
  intro i k hi hk
  obtain ⟨e,a,b⟩ := mem_row.mp hi
  obtain ⟨f,c,g⟩ := mem_row.mp hk
  have t : e = f := Sum.inr_injective (a.trans c.symm)
  rw [← b,← g,t]

theorem copies_active (i : Fin t) (d : ℕ) : (children (starCopies t d) (.inl i)).card = d := by
  let f (k : Fin d) : Copies t d := .inr (i,k)
  have e : children (starCopies t d) (.inl i) = univ.image f := by
    ext j
    rw [child_iff,mem_row,mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,rfl,h⟩
      have l : a = i := Sum.inl_injective h
      subst a
      exact ⟨b,mem_univ _,rfl⟩
    rintro ⟨k,_,rfl⟩
    exact ⟨(i,k),rfl,rfl⟩
  have g : Function.Injective f := by intro x y h; simpa [f] using h
  rw [e,card_image_of_injective _ g,card_univ,Fintype.card_fin]

theorem copies_dummy (e : Fin t × Fin d) : children (starCopies t d) (.inr e) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨v,_,h⟩ := mem_row.mp ((child_iff _ _ _).mp hi)
  change Sum.inl v.1 = Sum.inr e at h
  contradiction

def copiesPrice (t d : ℕ) (C : ℝ) : Copies t d → ℝ :=
  Sum.elim (fun _ => C) (fun _ => 1)

theorem price_product (t d : ℕ) (C : ℝ) : ∏ i, copiesPrice t d C i = C^t := by
  rw [Fintype.prod_sum_type]
  simp [copiesPrice]
end FormalResearch.Discrete.Paths.Fan
