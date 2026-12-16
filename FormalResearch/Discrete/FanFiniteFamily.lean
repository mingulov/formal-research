import FormalResearch.Discrete.FanFiniteSufficient

/-!
# Sharp criterion for a family under a growing target-alphabet cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x : ℝ} {m : ℕ}

theorem finite_pattern_test (hd : 1 ≤ d) (ht : 1 < t) (C : ℝ) :
    ∃ x K : ℝ, 1 < x ∧ x^d*finiteBound d t < 1 ∧ 1 ≤ K ∧
      ∀ m n : ℕ, m ≤ n → FiniteAll (clusterPattern d m n) (3*finiteSize t (m+1)) C →
        (n:ℝ)+1 ≤ K*x^(m+1) := by
  obtain ⟨x,K,P,l,u,c,p,_,a⟩ := finite_necessary hd ht C
  refine ⟨x,K,l,u,c,?_⟩
  intro m n s g
  have hp := (by positivity : 0 < 1/(1+t)).trans p
  have r := cluster_shape hd s
  obtain ⟨len,i,j⟩ := cluster_sizes d m n
  have w := a _ _ _ _ _ _ (by rw [i]; exact g hp) (cluster_repeats r) len
    (show parents (clusterPattern d m n) (.inl none) = clusterW d m n by
      rw [r.rows]; simp [r.separate]) (cluster_shared r).1 (cluster_shared r).2
  rw [i,j] at w
  push_cast at w
  exact w

/-- The two widths are m+1 and n+1, counting the common vertex.
The target priors can have zero entries and need not be identical. -/
theorem finite_family_iff {ι : Type} {m n : ι → ℕ}
    (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d) (s : ∀ k, m k ≤ n k) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern d (m k) (n k)) (3*finiteSize t (m k+1)) C) ↔
    ∃ x K : ℝ, 1 < x ∧ x^d*finiteBound d t < 1 ∧ 1 ≤ K ∧
      ∀ k, (n k:ℝ)+1 ≤ K*x^(m k+1) := by
  constructor
  · rintro ⟨C,g⟩
    obtain ⟨x,K,l,u,c,a⟩ := finite_pattern_test (show 1 ≤ d by omega) ht C
    exact ⟨x,K,l,u,c,fun k => a _ _ (s k) (g k)⟩
  rintro ⟨x,K,l,u,c,a⟩
  obtain ⟨C,g⟩ := finite_sufficient hd ht lt l c u
  refine ⟨C,?_⟩
  intro k
  obtain ⟨len,i,j⟩ := cluster_sizes d (m k) (n k)
  rw [← i]
  apply g _ _ _ _ _ _ (cluster_shape (by omega) (s k)) len
  rw [i,j]
  push_cast
  exact a k

theorem finite_critical_at (hd : 2 ≤ d) (ht : 1 < t) (lt : 1+t ≤ d)
    (nx : 1 < x) (z : x^d*finiteBound d t ≤ 1) (hp : 0 < P) (pl : P ≤ 1) :
    ∃ C : ℝ, ∀ m, FiniteAt (clusterPattern d m (clusterWidth x m))
      (3*finiteSize t (m+1)) P C := by
  have c : 1 ≤ 1+(x-1)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr nx.le))
  obtain ⟨C,g⟩ := finite_at_sufficient hd ht lt nx c z hp pl
  refine ⟨C,?_⟩
  intro m
  obtain ⟨len,i,j⟩ := cluster_sizes d m (clusterWidth x m)
  obtain ⟨s,_,a⟩ := cluster_width nx m
  rw [← i]
  apply g _ _ _ _ _ _ (cluster_shape (by omega) s) len
  rw [i,j]
  push_cast
  exact a

end FormalResearch.Discrete.Paths.Fan
