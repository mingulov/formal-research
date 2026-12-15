import FormalResearch.Discrete.FanStarMonotone

/-!
# Powers of a single star optimum

Disjoint copies have exact multiplicative price, including
the zero-copy case.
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


theorem one_copy (hd : 0 < d) :
    Rectangle (starCopies 1 d) {Sum.inl 0} (children (starCopies 1 d) (.inl 0)) := by
  refine ⟨singleton_nonempty _,card_pos.mp (by rw [copies_active]; exact hd),?_⟩
  intro j
  split
  · rename_i h; exact one_parent (copies_forest 1 d) h
  rename_i h
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨⟨x,y⟩,s,t⟩ := mem_row.mp ha
  exact h ((child_iff _ _ _).mpr (mem_row.mpr ⟨(x,y),s,congrArg Sum.inl (Subsingleton.elim x 0)⟩))

theorem copies_exact (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    ∃ B, 1 ≤ B ∧ ∀ t : ℕ, ∀ C, Atomic (starCopies t d) p R C ↔ B^t ≤ C := by
  have r := one_copy (show 0 < d by omega)
  have n : 0 < Paths.density p R := hp.trans_eq e.symm
  obtain ⟨B,h⟩ := atomic_min (rect_upper r (by rw [copies_active]; exact hd) p R n)
  refine ⟨B,cap_ge_one ((h B).mpr le_rfl),?_⟩
  intro t C
  have g := copies_forest t d
  rw [← price_product]
  apply atomic_tensor_iff g hp pl e
  rintro (i|i) c
  · have l := branch_rect g (i:=Sum.inl i) (card_pos.mp (by rw [copies_active]; omega))
    change _ ↔ B ≤ c
    rw [← h]
    exact ⟨star_mono l r (by rw [copies_active,copies_active]) n,
      star_mono r l (by rw [copies_active,copies_active]) n⟩
  have z := each_star g hp pl e (.inr i)
  rw [floor_small pl e (by simp [copies_dummy]),inv_one] at z
  exact ⟨cap_ge_one,enlarge z⟩
end FormalResearch.Discrete.Paths.Fan
