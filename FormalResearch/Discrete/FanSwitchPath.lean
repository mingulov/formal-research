import FormalResearch.Discrete.FanSwitchChunks

/-!
# Counting a subpath of the paired-clone path

Two nested masks differing in at most k entries are at most k
switches apart, irrespective of how their cells were ordered.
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

variable {R' : (Fin 2 → V) → Prop} {A B : Type} [Fintype A] [Fintype B]

variable {f : Fin 2 → X → Fin 6}
variable (L₁ : TwinFiber (f 1) 2 3 A) (L₀ : TwinFiber (f 0) 4 2 B)


omit [Fintype X] [Fintype A] [Fintype B] in
theorem mask_add (M T : Finset (A × B)) (h : Disjoint M T) :
    SwitchBudget T.card (flipMask L₁ L₀ M) (flipMask L₁ L₀ (M ∪ T)) := by
  induction T using Finset.induction_on with
  | empty => rw [union_empty]; exact .same _ _
  | insert x T t ih =>
    obtain ⟨a,b⟩ := x
    have d : Disjoint M T := h.mono_right (subset_insert _ _)
    have n : (a,b) ∉ M :=
      fun w => disjoint_left.mp h w (mem_insert_self _ _)
    rw [card_insert_of_notMem t,union_insert]
    exact .step (ih d) (mask_step L₁ L₀ _ a b (by simp [n,t]))

omit [Fintype X] [Fintype A] [Fintype B] in
theorem mask_path {M N : Finset (A × B)} (h : M ⊆ N) (t : N.card ≤ M.card+k) :
    SwitchBudget k (flipMask L₁ L₀ M) (flipMask L₁ L₀ N) := by
  have v := mask_add L₁ L₀ M (N \ M) disjoint_sdiff
  rw [union_sdiff_of_subset h,card_sdiff_of_subset h] at v
  exact v.mono (by omega)

include L₁ L₀ in
theorem mask_count : Fintype.card (A × B) ≤ Fintype.card X ^ 2 := by
  rw [Fintype.card_prod,sq]
  exact Nat.mul_le_mul (Fintype.card_le_of_injective L₁.left
      (Function.LeftInverse.injective L₁.from_left))
    (Fintype.card_le_of_injective L₀.left
      (Function.LeftInverse.injective L₀.from_left))
end FormalResearch.Discrete.Paths.Fan
