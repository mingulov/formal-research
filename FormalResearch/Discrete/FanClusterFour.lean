import FormalResearch.Discrete.FanClusterHierarchy

/-!
# An explicit four-row obstruction with all three-row restrictions bounded
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

/-- The concrete sequence 3s, 3s, 3s, 7^s + 1, s = k+1.
The last row meets the common small-row set in exactly one vertex. -/
theorem cluster_four :
    ∃ C : ℝ,
      (∀ k : ℕ, ∀ S : Finset (ClusterSite 3 (3*k+2) (7^(k+1))),
        ¬ (insert (.inl none) (clusterJ 3 (3*k+2) (7^(k+1))) ⊆ S) →
        Universal (crop (clusterPattern 3 (3*k+2) (7^(k+1))) S) C) ∧
      (∀ K : ℝ, ∀ᶠ k : ℕ in atTop,
        ¬ AtDensity (clusterPattern 3 (3*k+2) (7^(k+1))) (1/3) K) := by
  have b (k : ℕ) : 3*k+2 ≤ 7^(k+1) := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨C,t⟩ := cluster_proper (d:=3) (by decide)
    (by norm_num : (1:ℝ) < 39/20) (by norm_num : (1:ℝ) ≤ 2) (by norm_num [clusterBound])
  refine ⟨C,?_,?_⟩
  · intro k S g V _ p R hp
    obtain ⟨h,u,w⟩ := cluster_sizes 3 (3*k+2) (7^(k+1))
    refine t _ _ _ _ _ _ (cluster_shape (by decide : 1 ≤ 3) (b k)) h ?_ S g p R hp
    rw [u,w,show 3*k+2+1 = 3*(k+1) by omega,pow_mul]
    push_cast
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7)
      (by norm_num : (7:ℝ) ≤ (39/20)^3) (k+1)
    linarith only [a,one_le_pow₀ (n:=k+1) (by norm_num : (1:ℝ) ≤ 7)]
  intro K
  obtain ⟨x,n,e⟩ := cluster_critical (d:=3) (by decide)
  have v : x^3 ≤ 7 := by norm_num [clusterBound] at e; linarith
  have y : Tendsto (fun k : ℕ => 3*k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 3*k+2 by omega) tendsto_id
  filter_upwards [y.eventually (cluster_escape (by decide : 2 ≤ 3) n e K)] with k hk
  refine hk _ (b k) ?_
  rw [show 3*k+2+1 = 3*(k+1) by omega,pow_mul]
  push_cast
  exact (pow_le_pow_left₀ (by positivity) v (k+1)).trans (le_add_of_nonneg_right zero_le_one)

end FormalResearch.Discrete.Paths.Fan
