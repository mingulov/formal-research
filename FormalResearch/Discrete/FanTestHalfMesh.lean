import FormalResearch.Discrete.FanTestAtomMesh

/-!
# Cancelling the tag factor on every row

A flip at the observed coordinate and a second label
exchanges accepted and rejected signs on the trade block.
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


theorem slab_half (a b j : I) {g : TestLetter I → Prop}
    (i : I) (v : ZMod 2) (d : ∀ x : EvenTag I, g (.inr (j,x)) ↔ x.val i = v) :
    TestGrid (rowMesh I) (∑ x : EvenTag I,
      (tagLater a b).p (.inr (j,x)) * (if g (.inr (j,x)) then 1 else 0)) := by
  by_cases n : ∃ t, i ≠ t
  · obtain ⟨t,z⟩ := n
    let f (x : EvenTag I) := (tagLater a b).p (.inr (j,x)) *
      (if g (.inr (j,x)) then 1 else 0)
    have e : ∑ x, f x = ∑ x, f (tagFlip i t x) :=
      Fintype.sum_equiv (tag_twice i t).toPerm _ _ fun x => congrArg f ((tag_twice i t) x).symm
    have u (x : EvenTag I) : f x + f (tagFlip i t x) =
        tagSlots a b j / (Fintype.card (EvenTag I):ℝ) := by
      unfold f
      simp only [tagLater,flatLaw,flatWeights,d,flip_visible x z]
      rcases bit_options (x.val i) with q|q <;> rcases bit_options v with rfl|rfl <;>
        simp [q,CharTwo.add_self_eq_zero]
    have p : (0:ℝ) < Fintype.card (EvenTag I) := Nat.cast_pos.mpr
      (Fintype.card_pos_iff.mpr ⟨zeroTag I⟩)
    have q : ∑ x, f x = tagSlots a b j / 2 := by
      have l : ∑ x, (f x + f (tagFlip i t x)) = tagSlots a b j := by
        simp [u,mul_div_cancel₀ _ p.ne']
      rw [sum_add_distrib,← e] at l
      linarith
    change TestGrid _ (∑ x, f x)
    rw [q]
    exact mesh_slot_half _ _ _
  apply slab_const (H:=0=v)
  intro x
  have t : x.val i = 0 := by
    have l := x.property
    rw [sum_eq_single i] at l
    · exact l
    · exact fun k _ z => False.elim (n ⟨k,z.symm⟩)
    simp
  rw [d,t]

theorem mesh_test (a b : I) {g : TestLetter I → Prop}
    (d : ∀ j, (∃ h : Prop, ∀ x : EvenTag I, g (.inr (j,x)) ↔ h) ∨
      ∃ (i : I) (v : ZMod 2), ∀ x : EvenTag I, g (.inr (j,x)) ↔ x.val i = v) :
    TestGrid (rowMesh I) ((tagLater a b).mass g) := by
  rw [Law.mass,Law.av,Fintype.sum_sum_type,Fintype.sum_prod_type]
  refine tg_add (tg_sum fun i => tg_gate (mesh_six a b i)) (tg_sum ?_)
  intro j
  rcases d j with ⟨_,u⟩|⟨i,v,u⟩
  · exact slab_const a b _ u
  exact slab_half a b _ i v u
end FormalResearch.Discrete.Paths.Fan
