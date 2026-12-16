import FormalResearch.Discrete.FanCutoffTile

/-!
# Realizing the two cuts with exact area
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

theorem cut_capacity (h : CutGrid n e l s k t) (z : s ≤ n) :
    e ≤ (cutTile n k (n-t) (min s t) (s-t) (l-(n-k))).card := by
  have u : n-k ≤ l := by have := h.wide;omega
  rw [cut_tile_card _ _ _ _ (by omega : s-t ≤ n-t)]
  rcases le_total s t with f|f
  · rw [min_eq_left f,Nat.sub_eq_zero_of_le f,mul_zero,Nat.zero_min,add_zero]
    exact h.rows
  rw [min_eq_right f,← Nat.add_min_add_left]
  refine le_min ?_ ?_
  · rw [add_right_comm,← mul_add,Nat.add_sub_of_le f]
    exact h.rows
  rw [add_assoc,mul_comm (n-k),← mul_add,Nat.add_sub_of_le u,mul_comm k t]
  exact h.cols

/-- A subset is taken after allocating capacity. The low-degree
requirements are upper bounds for the final area, not the pre-trim area. -/
theorem cut_construct (h : CutGrid n e l s k t) (z : s ≤ n) :
    ∃ F : Finset (ℕ × ℕ), F.card = e ∧
      ∀ x y, (x,y) ∈ F → x<n ∧ y<n ∧ (cutRows F x ≤ s ∨ cutCols F y ≤ l) := by
  obtain ⟨F,b,d⟩ := exists_subset_card_eq (cut_capacity h z)
  refine ⟨F,d,?_⟩
  intro x y v
  have g : n-t+min s t ≤ n := by have := h.right;omega
  obtain ⟨p,q,a⟩ := cut_tile_mem h.left g (b v)
  refine ⟨p,q,?_⟩
  rcases a with a|a
  · left
    have w := cut_tile_rows n (n-t) (min s t) (s-t) (l-(n-k)) a
    refine (card_le_card (filter_subset_filter (fun i => i.1=x) b)).trans (w.trans ?_)
    omega
  right
  have w := cut_tile_cols n k (min s t) (s-t) (l-(n-k)) a
  refine (card_le_card (filter_subset_filter (fun i => i.2=y) b)).trans (w.trans ?_)
  have := h.wide
  omega

end FormalResearch.Discrete.Paths.Fan
