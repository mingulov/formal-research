import FormalResearch.Discrete.FanClusterUpper

/-!
# An exact family criterion detected by a single density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def ClusterFamily (F : Family) (d : ℕ) :=
  ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E), F A →
    ∃ (U W J : Finset I) (i j : I), ClusterRows (crop A (core A)) U W J i j ∧ J.card = d

def ClusterGrowth (F : Family) (d : ℕ) :=
  ∃ x K : ℝ, 1 < x ∧ x^d*clusterBound d < 1 ∧ 1 ≤ K ∧
    ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), F A →
      Repeats A U J → J.card = d → parents A j = W → i ∈ U → i ∈ W →
      (W.card:ℝ) ≤ K*x^U.card

def ClusterDensity (F : Family) (d : ℕ) :=
  ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
    F A → AtDensity A (1/d) C

theorem cluster_inherit (h : parents (crop A S) j = W) (n : i ∈ W) :
    parents A j = W := by
  rw [overlap_crop] at h
  split at h
  · exact h
  exact (notMem_empty _ (h.symm ▸ n)).elim

theorem cluster_density_growth {F : Family} (hd : 2 ≤ d) (h : ClusterDensity F d) :
    ClusterGrowth F d := by
  obtain ⟨C,q⟩ := h
  obtain ⟨x,K,n,l,c,t⟩ := cluster_necessary hd C
  exact ⟨x,K,n,l,c,fun A U W J i j f => t A U W J i j (q A f)⟩

theorem cluster_growth_uniform {F : Family} (hd : 2 ≤ d) (h : ClusterFamily F d)
    (q : ClusterGrowth F d) : UniformFamily F := by
  obtain ⟨x,K,n,l,c,t⟩ := q
  obtain ⟨C,s⟩ := cluster_sufficient hd n c l
  refine ⟨C,?_⟩
  intro I E _ _ A a V _ p R hp
  obtain ⟨U,W,J,i,j,r,m⟩ := h A a
  obtain ⟨u,v⟩ := cluster_shared r
  have b : Repeats A U J := fun k hk => cluster_inherit (cluster_repeats r k hk) u
  have y : parents A j = W := cluster_inherit (by rw [r.rows]; simp [r.separate]) v
  exact reattach hp (s _ _ _ _ _ _ r m (t A U W J i j a b m y u v) p R hp)

/-- Arbitrary finite priors and positive-density relations. The remaining
rows, disjoint from the core, may have unbounded widths and multiplicity. -/
theorem cluster_iff {F : Family} (hd : 2 ≤ d) (h : ClusterFamily F d) :
    UniformFamily F ↔ ClusterGrowth F d := by
  refine ⟨?_,cluster_growth_uniform hd h⟩
  rintro ⟨C,t⟩
  exact cluster_density_growth hd ⟨C,fun A a => at_density (t A a) (cluster_density_pos hd).1⟩

/-- A single prescribed density detects failure of boundedness. -/
theorem cluster_one_density {F : Family} (hd : 2 ≤ d) (h : ClusterFamily F d) :
    UniformFamily F ↔ ClusterDensity F d := by
  refine ⟨?_,fun g => cluster_growth_uniform hd h (cluster_density_growth hd g)⟩
  rintro ⟨C,t⟩
  exact ⟨C,fun A a => at_density (t A a) (cluster_density_pos hd).1⟩

end FormalResearch.Discrete.Paths.Fan
