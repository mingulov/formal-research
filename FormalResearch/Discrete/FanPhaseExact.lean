import FormalResearch.Discrete.FanPhaseHigh

/-!
# Exact criterion for fixed density and arbitrary caps of at least three
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n N : ι → ℕ}

/-- Widths m+1 and n+1. Neither caps nor widths need be monotone or
even tend to infinity. The cap and both widths vary with the index. -/
theorem phase_exact (hd : 2 ≤ d) (hp : 0 < P) (pl : P ≤ 1/2)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern d (m k) (n k)) (N k) P C) ↔
      ∃ t K : ℝ, PhaseOdds P t ∧ 1 ≤ K ∧
        ∀ k, phaseRate d (m k+1) (n k+1) (N k/3) P t ≤ K := by
  have h : 1 ≤ d := by omega
  constructor
  · rintro ⟨C,v⟩
    obtain ⟨t,K,od,kc,g⟩ := phase_necessary h hp pl C
    refine ⟨t,K,od,kc,?_⟩
    intro k
    have a := l k
    have r := cluster_shape h (s k)
    obtain ⟨len,i,j⟩ := cluster_sizes d (m k) (n k)
    have w := g _ _ _ _ _ _ (N k/3) (by omega)
      (phase_weaken (v k) (by omega) le_rfl) (cluster_repeats r) len
      (show parents (clusterPattern d (m k) (n k)) (.inl none) = clusterW d (m k) (n k)
        by rw [r.rows]; simp [r.separate]) (cluster_shared r).1 (cluster_shared r).2
    rwa [i,j] at w
  rintro ⟨t,K,od,kc,g⟩
  obtain ⟨C,u⟩ := phase_sufficient hd hp (by linarith only [pl]) od kc
  refine ⟨C,?_⟩
  intro k
  obtain ⟨len,i,j⟩ := cluster_sizes d (m k) (n k)
  apply u _ _ _ _ _ _ _ (l k) (cluster_shape h (s k)) len
  rw [i,j]
  exact g k

theorem phase_full (hd : 2 ≤ d) (hp : 0 < P)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern d (m k) (n k)) (N k) P C) ↔
      1/2 < P ∨ (P ≤ 1/2 ∧ ∃ t K : ℝ, PhaseOdds P t ∧ 1 ≤ K ∧
        ∀ k, phaseRate d (m k+1) (n k+1) (N k/3) P t ≤ K) := by
  rcases le_or_gt P (1/2) with h|h
  · rw [or_iff_right (not_lt.mpr h),and_iff_right h]
    exact phase_exact hd hp h s l
  rw [or_iff_left (fun t => h.not_ge t.1),iff_true_intro h,iff_true]
  obtain ⟨C,g⟩ := phase_high hd h
  refine ⟨C,?_⟩
  intro k V _ _ p R e
  exact g _ _ _ _ _ _ (cluster_shape (by omega) (s k)) (cluster_sizes _ _ _).1 p R e

end FormalResearch.Discrete.Paths.Fan
