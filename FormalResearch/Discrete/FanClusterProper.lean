import FormalResearch.Discrete.FanClusterCrop

/-!
# One factor covers every proper row crop even at the critical rate
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x : ℝ}

/-- All actual row restrictions of size at most d share a factor, even
when the ambient shape is just at its own forbidden critical base. -/
theorem cluster_proper (hd : 3 ≤ d) (nx : 1 < x) (kc : 1 ≤ K)
    (v : x^(d-1)*clusterBound (d-1) < 1) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → J.card = d →
      (W.card:ℝ) ≤ K*x^U.card →
      ∀ S : Finset I, ¬ (insert j J ⊆ S) → Universal (crop A S) C := by
  obtain ⟨C,t⟩ := cluster_at_most hd nx kc v
  obtain ⟨k,_,m⟩ := exists_max_image (range (d+1)) loss
    (show (range (d+1)).Nonempty from ⟨0,by simp⟩)
  refine ⟨max C (max 1 (loss k)),?_⟩
  intro I E _ _ A U W J i j r len b S g V _ p R hp
  by_cases n : j ∈ S ∧ (J ∩ S).Nonempty
  · have q : ¬ J ⊆ S := fun e => g (insert_subset n.1 e)
    have a : (J ∩ S).card < d := by
      rw [← len]
      exact card_lt_card ⟨inter_subset_left,fun z => q (z.trans inter_subset_right)⟩
    exact enlarge (t _ _ _ _ _ _ (cluster_crop_shape r n.1 n.2) a b p R hp) (le_max_left _ _)
  by_cases y : 2 ≤ (J ∩ S).card
  · have w : j ∉ S := fun h => n ⟨h,card_pos.mp (by omega)⟩
    have a : (J ∩ S).card ≤ d := (card_le_card inter_subset_left).trans_eq len
    exact enlarge (cluster_rect_crop r w y p R hp)
      (((m _ (mem_range.mpr (Nat.lt_succ_of_le a))).trans (le_max_right _ _)).trans
        (le_max_right _ _))
  have u : j ∉ S ∧ (J ∩ S).card ≤ 1 ∨ (J ∩ S).card = 0 := by
    by_cases h : (J ∩ S).card = 0
    · exact Or.inr h
    exact Or.inl ⟨fun e => n ⟨e,card_pos.mp (by omega)⟩,by omega⟩
  exact enlarge (cluster_crop_unit r u p R hp) ((le_max_left _ _).trans (le_max_right _ _))

end FormalResearch.Discrete.Paths.Fan
