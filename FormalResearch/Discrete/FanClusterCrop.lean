import FormalResearch.Discrete.FanClusterPair

/-!
# Classifying all proper subfamilies of the repeated block and its large row
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem cluster_crop_rows (r : ClusterRows A U W J i j) (S : Finset I) (k : I) :
    parents (crop A S) k =
      if k ∈ J ∩ S then U else if k = j ∧ j ∈ S then W else ∅ := by
  rw [overlap_crop,r.rows]
  by_cases t : k = j
  · simp [t,r.separate]
  by_cases u : k ∈ S <;> by_cases v : k ∈ J <;> simp [t,u,v]

theorem cluster_singleton (A : Pattern 2 I E) (T : Finset I)
    (a : T.card ≤ 1) (g : ∀ k, (parents A k).Nonempty → k ∈ T) :
    Universal A 1 := by
  intro V _ p R hp
  refine unit_law ?_ p R hp
  intro e f _
  exact card_le_one.mp a _ (g _ ⟨_,mem_row.mpr ⟨e,rfl,rfl⟩⟩)
    _ (g _ ⟨_,mem_row.mpr ⟨f,rfl,rfl⟩⟩)

theorem cluster_rect_crop (r : ClusterRows A U W J i j) (g : j ∉ S)
    (b : 2 ≤ (J ∩ S).card) : Universal (crop A S) (loss (J ∩ S).card) := by
  refine rect_upper (U:=U) ⟨⟨i,(cluster_shared r).1⟩,card_pos.mp (by omega),?_⟩ b
  intro k
  simp [cluster_crop_rows r,g]

theorem cluster_crop_unit (r : ClusterRows A U W J i j)
    (g : j ∉ S ∧ (J ∩ S).card ≤ 1 ∨ (J ∩ S).card = 0) :
    Universal (crop A S) 1 := by
  rcases g with ⟨v,l⟩|l
  · refine cluster_singleton _ _ l ?_
    intro k h
    by_contra a
    simp [cluster_crop_rows r,v,a] at h
  refine cluster_singleton _ {j} (by simp) ?_
  intro k h
  by_contra a
  rw [mem_singleton] at a
  simp [cluster_crop_rows r,card_eq_zero.mp l,a] at h

theorem cluster_crop_shape (r : ClusterRows A U W J i j)
    (g : j ∈ S) (e : (J ∩ S).Nonempty) :
    ClusterRows (crop A S) U W (J ∩ S) i j := by
  refine ⟨e,fun t => r.separate (mem_inter.mp t).1,r.shared,r.size,?_⟩
  intro k
  simp [cluster_crop_rows r,g]

end FormalResearch.Discrete.Paths.Fan
