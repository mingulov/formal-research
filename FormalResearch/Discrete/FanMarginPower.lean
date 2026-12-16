import FormalResearch.Discrete.FanMarginRepeat

/-!
# Exponential separation on the same pair of relations

A common upper cap on the spread star and a strictly larger
lower cap on the block star tensorize separately at every length.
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


theorem power_gap (t : ℕ) (hd : 2 ≤ d) (pl : P < 1)
    (w : Room d P q a) (g : MarginRoom P a τ) (s : SlotRoom (P*q) u)
    (h : MarginSpare d P q a τ) :
    let p := sides (earlySix g) (lateSix s)
    Atomic (starCopies t d) p (predicateSix spreadSix) ((spreadOffer d P q a τ u)⁻¹ ^ t) ∧
    ∀ C, Atomic (starCopies t d) p (predicateSix blockSix) C →
      (blockOffer d P q a τ u)⁻¹ ^ t ≤ C := by
  intro p
  let D := starCopies t d
  have r := copies_forest t d
  have x := w.2.2.2.2.1
  obtain ⟨e,e',_⟩ := matched_six g s x
  have n := block_offer_pos d g s w.1
  have m := n.trans (offer_gap hd g s)
  have f (i : Fin t) :
      Rectangle (crop D (children D (.inl i))) {.inl i} (children D (.inl i)) :=
    branch_rect r (card_pos.mp (by rw [copies_active]; omega))
  constructor
  · rw [← price_product t d]
    apply atomic_paste r g.1 pl e'
    rintro (i|i)
    · apply star_prepaid (f i) g.1 pl m e'
      change Prepaid (lateSix s) spreadSix _ _ _ (earlySix g).p
      have l := copies_active i d
      have hd' : 2 ≤ (children D (.inl i)).card := l.symm ▸ hd
      have w' : Room (children D (.inl i)).card P q a := l.symm ▸ w
      have h' : MarginSpare (children D (.inl i)).card P q a τ := l.symm ▸ h
      have j := spread_prepaid hd' pl w' g s h'
      rw [l] at j
      exact j
    have j := each_star r g.1 pl e' (.inr i)
    rw [floor_small pl e' (by simp [copies_dummy]),inv_one] at j
    exact j
  intro C y
  rw [← price_product t d]
  refine atomic_tensor_lower r g.1 pl e ?_ ?_ y
  · rintro (i|i)
    · exact inv_pos.mpr n
    exact one_pos
  rintro (i|i) c l
  · have j := aligned_offer (f i) g s x l
    rw [copies_active] at j
    exact (inv_le_iff_one_le_mul₀ n).mpr j
  exact cap_ge_one l
end FormalResearch.Discrete.Paths.Fan
