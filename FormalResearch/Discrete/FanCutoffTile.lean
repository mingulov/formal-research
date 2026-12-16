import FormalResearch.Discrete.FanCutoffSlots

/-!
# Tightening two opposite rectangular cuts simultaneously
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

/-- First k rows are restricted. First m columns are low. Fill a
u-column strip at the top right and the complete bottom left. -/
def cutTile (n k m u r c : ℕ) :=
  ((range k ×ˢ Ico m (m+u)) ∪ (Ico k n ×ˢ range m)) ∪ cutSlots k m r c

theorem cut_tile_card (n k u c : ℕ) (l : r ≤ m) :
    (cutTile n k m u r c).card =
      k*u+(n-k)*m+min (k*r) (m*c) := by
  have a : Disjoint (range k ×ˢ Ico m (m+u)) (Ico k n ×ˢ range m) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h v
    simp only [mem_product,mem_range,mem_Ico] at h v
    omega
  have b : Disjoint ((range k ×ˢ Ico m (m+u)) ∪ (Ico k n ×ˢ range m)) (cutSlots k m r c) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h v
    obtain ⟨p,q⟩ := cut_slots_mem v
    simp only [mem_union,mem_product,mem_range,mem_Ico] at h
    omega
  rw [cutTile,card_union_of_disjoint b,card_union_of_disjoint a,cut_slots_card _ _ l,
    card_product,card_product,card_range,card_range,Nat.card_Ico,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem cut_tile_mem (p : k ≤ n) (q : m+u ≤ n)
    (v : (x,y) ∈ cutTile n k m u r c) : x<n ∧ y<n ∧ (x<k ∨ y<m) := by
  rcases mem_union.mp v with f|f
  · simp only [mem_union,mem_product,mem_range,mem_Ico] at f
    omega
  have b := cut_slots_mem f
  omega

theorem cut_tile_rows (n m u r c : ℕ) (g : x<k) :
    cutRows (cutTile n k m u r c) x ≤ u+r := by
  have t : (cutTile n k m u r c).filter (fun z => z.1=x) ⊆
      ({x} ×ˢ Ico m (m+u)) ∪ (cutSlots k m r c).filter (fun z => z.1=x) := by
    rintro ⟨i,j⟩ w
    simp only [cutTile,mem_filter,mem_union,mem_product,mem_range,mem_Ico,mem_singleton] at w ⊢
    rcases w with ⟨p|p,d⟩
    · left;omega
    exact Or.inr ⟨p,d⟩
  refine ((card_le_card t).trans (card_union_le _ _)).trans ?_
  rw [card_product,card_singleton,one_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
  exact Nat.add_le_add_left (cut_slots_rows k m r c x) _

theorem cut_tile_cols (n k u r c : ℕ) (g : y<m) :
    cutCols (cutTile n k m u r c) y ≤ n-k+c := by
  have t : (cutTile n k m u r c).filter (fun z => z.2=y) ⊆
      (Ico k n ×ˢ {y}) ∪ (cutSlots k m r c).filter (fun z => z.2=y) := by
    rintro ⟨i,j⟩ w
    simp only [cutTile,mem_filter,mem_union,mem_product,mem_range,mem_Ico,mem_singleton] at w ⊢
    rcases w with ⟨p|p,d⟩
    · left;omega
    exact Or.inr ⟨p,d⟩
  refine ((card_le_card t).trans (card_union_le _ _)).trans ?_
  rw [card_product,card_singleton,mul_one,Nat.card_Ico]
  exact Nat.add_le_add_left (cut_slots_cols k m r c y) _

end FormalResearch.Discrete.Paths.Fan
