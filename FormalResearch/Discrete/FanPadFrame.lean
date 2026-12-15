import FormalResearch.Discrete.FanPadCounts

/-!
# An integer-sized frame with no dead letters

Prescribe all new diagonal cells, then fill arbitrarily outside
the old square up to the exact target count.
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

variable {H₁ H₂ : (Fin 2 → X) → Prop} {M : Finset ((X ⊕ Y) × (X ⊕ Y))}


def inside (Y : Type) (z : X × X) : (X ⊕ Y) × (X ⊕ Y) := (.inl z.1,.inl z.2)

def border (X Y : Type) [Fintype X] [Fintype Y] :=
  (univ : Finset ((X ⊕ Y) × (X ⊕ Y))) \ univ.image (inside (X:=X) Y)

def extras (X Y : Type) [Fintype Y] :=
  univ.image (fun i : Y => (Sum.inr i,Sum.inr i) : Y → (X ⊕ Y) × (X ⊕ Y))

omit [Fintype X] in
theorem inside_inj (Y : Type) : Function.Injective (inside (X:=X) Y) := by
  rintro ⟨i,j⟩ ⟨x,y⟩; simp [inside]

theorem frame_sizes (X Y : Type) [Fintype X] [Fintype Y] :
    extras X Y ⊆ border X Y ∧ (extras X Y).card = Fintype.card Y ∧
    (border X Y).card + Fintype.card X ^ 2 = Fintype.card (X ⊕ Y)^2 := by
  constructor
  · intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    simp [border,inside]
  have k : Function.Injective (fun i : Y => (Sum.inr i, Sum.inr i) : Y → (X ⊕ Y) × (X ⊕ Y)) := by
    intro i j; simp
  constructor
  · exact (card_image_of_injective _ k).trans card_univ
  have t := card_sdiff_add_card_eq_card
    (subset_univ (univ.image (inside (X:=X) Y)))
  rw [card_image_of_injective _ (inside_inj Y),card_univ,card_univ,
    Fintype.card_prod,Fintype.card_prod,← sq,← sq] at t
  exact t

theorem frame_pick (h : Fintype.card Y ≤ k) (t : k ≤ (border X Y).card) :
    ∃ M, extras X Y ⊆ M ∧ M ⊆ border X Y ∧ M.card = k := by
  obtain ⟨e,z,_⟩ := frame_sizes X Y
  have n : k-(extras X Y).card ≤ (border X Y \ extras X Y).card := by
    rw [card_sdiff_of_subset e]; omega
  obtain ⟨U,a,l⟩ := le_card_iff_exists_subset_card.mp n
  exact ⟨extras X Y ∪ U,subset_union_left,union_subset e (a.trans sdiff_subset),
    by rw [card_union_of_disjoint (disjoint_sdiff.mono_right a),l];omega⟩
end FormalResearch.Discrete.Paths.Fan
