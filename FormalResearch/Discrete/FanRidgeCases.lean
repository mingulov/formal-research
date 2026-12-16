import FormalResearch.Discrete.FanRidgePin

/-!
# An ordinary repetition also forces a bridge
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem ridge_cases (r : ClusterRows A U W J i j)
    (z : Assignment 2 I (CuspLetter m)) (f : fits A (cuspRel m) z) :
    (∃ t, overlapAll W (fun s => cuspRel m (sides s (cuspCold m t))) z) ∨
    (∀ k ∈ J, z 0 k = some none) ∨
    (∃ t : Fin m, z 1 i = some (some t) ∧ ∀ k ∈ J, z 0 k = some (some t)) ∨
    (∃ t : Fin m, overlapAll U (fun s => s = some (some t)) z) := by
  rcases cusp_cases r z f with a|⟨(_|t),b⟩|c
  · exact .inl a
  · exact .inr (.inl b)
  swap
  · exact .inr (.inr (.inr c))
  have h := f
  rw [← scan_parents] at h
  have u : parents A j = W := by rw [r.rows,if_neg r.separate,if_pos rfl]
  have g : overlapAll W (fun s => cuspRel m (sides s (z 0 j))) z :=
    fun k v => h k j (by rwa [u])
  rcases e : z 0 j with _|(_|w)
  · rw [e] at g
    exact .inl ⟨none,g⟩
  swap
  · rw [e] at g
    exact .inl ⟨some w,g⟩
  rw [e] at g
  obtain ⟨k,a⟩ := r.nonempty
  have v := repeated_valid (cluster_repeats r) _ z f k a i (cluster_shared r).1
  rw [b k a] at v
  have l : z 1 i = none ∨ z 1 i = some (some t) := v
  exact .inr (.inr (.inl ⟨t,l.resolve_left (g i (cluster_shared r).2),b⟩))

end FormalResearch.Discrete.Paths.Fan
