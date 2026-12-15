import FormalResearch.Discrete.FanFlipRational

/-!
# Positive weighted examples at every density below the switch

The same two relations change four entries. Their unit behavior
extends from the largest single star to any star forest.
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


theorem flip_at (hd : 2 ≤ d) (pl : P < 1)
    (f : ¬FullMixed d P) (l : FlipWindow d P q) (s : SlotRoom (P*q) u)
    (g : FlipRoom P (P*q) (exactHigh d P q τ u) τ u)
    (n : InternalSpare d P q (exactHigh d P q τ u) τ) :
    UnitChange (starCopies 1 d) (sides (exactSix g) (lateSix s)) P
      (predicateSix (trimSix blockSix)) (predicateSix (trimSix spreadSix)) := by
  have v := one_copy (show 0 < d by omega)
  have w := flip_witness (P:=P) (q:=q) (u:=u) (τ:=τ) v
  rw [copies_active] at w
  exact w hd pl f l s g n

theorem flip_forest {R' : (Fin 2 → V) → Prop} (g : DisjointStars D) (hd : 2 ≤ d)
    (v : largestBranch D = d) (hp : 0 < P) (pl : P < 1)
    (h : UnitChange (starCopies 1 d) p P R R') :
    UnitChange D p P R R' := by
  obtain ⟨e,e',a,b,k,z⟩ := h
  exact ⟨e,e',a,b,(forest_unit_at g hd v hp pl e').mpr k,
    fun t => z ((forest_unit_at g hd v hp pl e).mp t)⟩

theorem flip_weighted (g : DisjointStars D) (hd : 2 ≤ largestBranch D)
    (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed (largestBranch D) P) :
    ∃ p : Fin 2 → Law (Fin 6), (∀ j i, 0 < (p j).p i) ∧
      UnitChange D p P (predicateSix (trimSix blockSix)) (predicateSix (trimSix spreadSix)) := by
  obtain ⟨q,l⟩ := flip_window hd hp pl f
  obtain ⟨u,τ,s,b,n⟩ := flip_parameters hd hp pl l
  exact ⟨_,flip_support b s,flip_forest g hd rfl hp pl (flip_at hd pl f l s b n)⟩
end FormalResearch.Discrete.Paths.Fan
