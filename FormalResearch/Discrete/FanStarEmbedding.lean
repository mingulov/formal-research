import FormalResearch.Discrete.FanFlipCover

/-!
# Embedding the active indices of one star into another

The two sides may use different embeddings. No injection is
required on isolated coordinates.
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

variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}
variable {J' U' : Finset I'} {i' : I'} {B' T' : Scope 2 I'} {f : Fin 2 → I' → I}


omit [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I'] in
theorem part_embed (i : I) (h : J'.card ≤ J.card) :
    ∃ f : I' → I, Set.InjOn f (↑J' : Set I') ∧ ∀ j ∈ J', f j ∈ J := by
  obtain ⟨e⟩ : Nonempty (↥J' ↪ ↥J) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using h)
  let f (x : I') := if h : x ∈ J' then (e ⟨x,h⟩).val else i
  have t (x : I') (hx : x ∈ J') : f x = (e ⟨x,hx⟩).val := dif_pos hx
  refine ⟨f,?_,fun x hx => (t x hx).symm ▸ (e ⟨x,hx⟩).property⟩
  intro x hx y hy k
  rw [t x hx,t y hy] at k
  exact congrArg Subtype.val (e.injective (Subtype.ext k))

def subLetters (f : Fin 2 → I' → I) (z : Assignment 2 I V) : Assignment 2 I' V :=
  fun j i => z j (f j i)

theorem sub_pins [Nonempty I'] (h : ∀ j, Set.InjOn (f j) (↑(T' j) : Set I'))
    (w : Assignment 2 I' V) (ν : Law (Assignment 2 I V)) (p : Fin 2 → Law V) :
    ∃ z : Assignment 2 I V, let T : Scope 2 I := fun j => (T' j).image (f j)
      (ν.map (subLetters f)).mass (pin T' w) = ν.mass (pin T z) ∧
        (Paths.prior p).mass (pin T' w) = (Paths.prior p).mass (pin T z) := by
  let z : Assignment 2 I V := fun j i => w j (Function.invFunOn (f j) (T' j : Set I') i)
  have e (j) (i) (hi : i ∈ T' j) : z j (f j i) = w j i :=
    congrArg (w j) ((h j).leftInvOn_invFunOn hi)
  refine ⟨z,?_⟩
  intro T
  constructor
  · rw [Law.mass_map]
    congr 1
    ext x
    constructor
    · intro t j i hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact (t j y hy).trans (e j y hy).symm
    intro t j i hi
    exact (t j (f j i) (mem_image_of_mem _ hi)).trans (e j i hi)
  rw [pin_mass,pin_mass]
  apply prod_congr rfl
  intro j _
  unfold T
  rw [prod_image (h j)]
  exact prod_congr rfl fun i hi => congrArg (p j).p (e j i hi).symm
end FormalResearch.Discrete.Paths.Fan
