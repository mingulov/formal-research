import FormalResearch.Discrete.FanTestLedger

/-!
# Charging restricted iid slabs

Every subevent of an accepted product has a mixed charge
bounded by the remaining power of its row mass.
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


variable {F₀ : V → Prop} {G₀ : V → V → Prop} {v₁ v₂ : V} {α₁ β₁ : Law V} {w₁ : I → V}


theorem slab_mass (β : Law V) (G : V → Prop) (s : S ⊆ J) (x : I → V)
    {B : (I → V) → Prop} (h : ∀ y, B y → acceptsPin G J y) :
    (iid I β).mass (fun y => B y ∧ onSet S x y) ≤
      β.mass G ^ (J.card-S.card) * leafPrior β S x := by
  let f (i : I) (z : V) := if i ∈ S then z=x i else i ∈ J → G z
  have v : ∀ y, B y ∧ onSet S x y → ∀ i, f i (y i) := by
    intro y b i
    unfold f
    split
    next t => exact b.2 i t
    exact h y b.1 i
  refine (Law.mass_le _ v).trans (le_of_eq ?_)
  rw [iid,block_mass,← prod_subset (subset_univ J) (f:=fun i => β.mass (f i)) ?_]
  · rw [← prod_sdiff s,← card_sdiff_of_subset s,← prod_const]
    apply congrArg₂ (· * ·)
    · apply prod_congr rfl
      intro i e
      obtain ⟨a,b⟩ := mem_sdiff.mp e
      simp [f,a,b]
    unfold leafPrior
    apply prod_congr rfl
    intro i e
    simp [f,e,Law.mass_single]
  intro i _ z
  simp [f,z,mt (@s i) z,Law.mass,Law.av_const]

theorem mass_restricted (p : Law V) (B H : V → Prop) :
    p.mass B * (restrictLaw p B).mass H = p.mass (fun y => B y ∧ H y) := by
  rcases (p.mass_nonneg B).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact le_antisymm (p.mass_nonneg _) ((p.mass_le fun _ v => v.1).trans h.ge)
  exact restrict_mass p h H

def retainSlab (β : Law V) (J : Finset I) (P : ℝ) (B : (I → V) → Prop) :=
  (iid I β).mass B / P^J.card

theorem slab_charge (hp : 0 < P) (β : Law V) (G : V → Prop) (s : S ⊆ J) (x : I → V)
    {B : (I → V) → Prop} (h : ∀ y, B y → acceptsPin G J y) :
    retainSlab β J P B * leafCost P (restrictLaw (iid I β) B) S x ≤
      (β.mass G/P) ^ (J.card-S.card) * leafPrior β S x := by
  unfold retainSlab leafCost
  have z : P ^ J.card = P^(J.card-S.card)*P^S.card := by
    rw [← pow_add,Nat.sub_add_cancel (card_le_card s)]
  rw [div_pow,z]
  field_simp
  simpa only [← mass_restricted] using slab_mass β G s x h
end FormalResearch.Discrete.Paths.Fan
