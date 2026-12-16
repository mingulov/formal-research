import FormalResearch.Discrete.FanClusterCritical

/-!
# No finite row-test characterization of uniform boundedness
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem cluster_restrictions (hd : 3 ≤ d) {x : ℝ} (nx : 1 < x)
    (e : x^d*clusterBound d = 1) :
    ∃ C : ℝ, ∀ m : ℕ, ∀ S : Finset (ClusterSite d m (clusterWidth x m)),
      ¬ (insert (.inl none) (clusterJ d m (clusterWidth x m)) ⊆ S) →
      Universal (crop (clusterPattern d m (clusterWidth x m)) S) C := by
  have k : 1 ≤ 1+(x-1)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr nx.le))
  obtain ⟨C,t⟩ := cluster_proper hd nx k
    (cluster_smaller (by omega) (by omega) nx e.le)
  refine ⟨C,?_⟩
  intro m S h V _ p R hp
  obtain ⟨a,_,b⟩ := cluster_width nx m
  obtain ⟨len,u,w⟩ := cluster_sizes d m (clusterWidth x m)
  refine t _ _ _ _ _ _ (cluster_shape (show 1 ≤ d by omega) a) len ?_ S h p R hp
  rw [u,w]
  simpa only [Nat.cast_add,Nat.cast_one] using b

/-- For every d ≥ 3, all proper row restrictions of a single family
have a common factor, but the full d+1 rows defeat every fixed factor
eventually, even if one tests only at density 1/d. -/
theorem cluster_hierarchy (hd : 3 ≤ d) :
    ∃ x C : ℝ, 1 < x ∧ x^d*clusterBound d = 1 ∧
      (∀ m : ℕ, ∀ S : Finset (ClusterSite d m (clusterWidth x m)),
        ¬ (insert (.inl none) (clusterJ d m (clusterWidth x m)) ⊆ S) →
        Universal (crop (clusterPattern d m (clusterWidth x m)) S) C) ∧
      (∀ K : ℝ, ∀ᶠ m : ℕ in atTop,
        ¬ AtDensity (clusterPattern d m (clusterWidth x m)) (1/d) K) := by
  have a : 2 ≤ d := by omega
  obtain ⟨x,n,e⟩ := cluster_critical a
  obtain ⟨C,t⟩ := cluster_restrictions hd n e
  refine ⟨x,C,n,e,t,?_⟩
  intro K
  filter_upwards [cluster_escape a n e K] with m hm
  exact hm _ (cluster_width n m).1 (cluster_width n m).2.1

/-- No fixed maximum number of later rows in a restriction test can
characterize boundedness, even allowing all earlier sites in every test. -/
theorem cluster_no_finite_row_test (k : ℕ) :
    ∃ x C : ℝ, (∀ m : ℕ, ∀ S : Finset (ClusterSite (max 3 k) m (clusterWidth x m)),
      S.card ≤ k → Universal (crop (clusterPattern (max 3 k) m (clusterWidth x m)) S) C) ∧
      (∀ K : ℝ, ∀ᶠ m : ℕ in atTop,
        ¬ Universal (clusterPattern (max 3 k) m (clusterWidth x m)) K) := by
  have a : 3 ≤ max 3 k := le_max_left _ _
  obtain ⟨x,C,_,_,t,v⟩ := cluster_hierarchy a
  refine ⟨x,C,?_,?_⟩
  · intro m S s V _ p R hp
    refine t m S ?_ p R hp
    intro h
    have z := card_le_card h
    rw [card_insert_of_notMem (by simp [clusterJ]),(cluster_sizes _ _ _).1] at z
    omega
  intro K
  filter_upwards [v K] with m hm
  exact fun h => hm (at_density h (cluster_density_pos (by omega)).1)

end FormalResearch.Discrete.Paths.Fan
