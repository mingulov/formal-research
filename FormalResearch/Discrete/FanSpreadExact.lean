import FormalResearch.Discrete.FanSpreadBinary

/-!
# A moving-density criterion and a quantitative upgrade to independent draws
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

/-- Any binary guarantee, even from a correlated joint sampler, can
be replaced uniformly by independent coordinate restrictions. -/
theorem spread_upgrade (r : ClusterRows A U W J i j)
    (hp : 0 < P) (c : 1 ≤ C) (v : FiniteAt A 2 P C) :
    SpreadAt A 2 P (exp (768*C^2)) := by
  rw [show 768*C^2 = 48*(16*C^2) by ring]
  exact spread_binary r hp (by nlinarith only [c]) (dichotomy_necessary r hp c v)
    (fun a => (spread_one_cost r a hp c v).trans (by linarith only [sq_nonneg C]))

variable {ι : Type} {m n copies : ι → ℕ} {ρ : ι → ℝ}

def spreadTest (d a b : ℕ) (P K : ℝ) :=
  dichotomyScore a b P ≤ K ∧ (a = 1 → (d:ℝ)*(1-P) ≤ K)

/-- Both the multiplicity and the positive density may vary with
the two widths. The test allows negative scores above one half. -/
theorem spread_binary_iff (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : ∀ k, 0 < ρ k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern (copies k) (m k) (n k)) 2 (ρ k) C) ↔
      ∃ K : ℝ, 1 ≤ K ∧ ∀ k, spreadTest (copies k) (m k+1) (n k+1) (ρ k) K := by
  constructor
  · rintro ⟨C,f⟩
    have c : 1 ≤ max 1 C := le_max_left _ _
    refine ⟨16*(max 1 C)^2,by nlinarith only [c],?_⟩
    intro k
    have r := cluster_shape (hd k) (s k)
    obtain ⟨len,i,j⟩ := cluster_sizes (copies k) (m k) (n k)
    refine ⟨?_,?_⟩
    · rw [← i,← j]
      exact dichotomy_necessary r (hp k) c (phase_weaken (f k) le_rfl (le_max_right _ _))
    intro a
    rw [← len]
    exact (spread_one_cost r (i.trans a) (hp k) c
      (phase_weaken (f k) le_rfl (le_max_right _ _))).trans
      (by linarith only [sq_nonneg (max 1 C)])
  rintro ⟨K,c,w⟩
  refine ⟨exp (48*K),?_⟩
  intro k V _ size p R e
  obtain ⟨len,i,j⟩ := cluster_sizes (copies k) (m k) (n k)
  exact spread_atomic (spread_binary (cluster_shape (hd k) (s k))
    (hp k) c (by rw [i,j]; exact (w k).1)
    (by rw [i,len]; exact (w k).2) size p R e)

theorem spread_independent (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : ∀ k, 0 < ρ k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern (copies k) (m k) (n k)) 2 (ρ k) C) ↔
      ∃ C : ℝ, ∀ k, SpreadAt (clusterPattern (copies k) (m k) (n k)) 2 (ρ k) C := by
  constructor
  · rintro ⟨C,f⟩
    exact ⟨exp (768*(max 1 C)^2),fun k =>
      spread_upgrade (cluster_shape (hd k) (s k)) (hp k) (le_max_left _ _)
        (phase_weaken (f k) le_rfl (le_max_right _ _))⟩
  rintro ⟨C,f⟩
  refine ⟨C,?_⟩
  intro k V _ size p R e
  exact spread_atomic (f k size p R e)

end FormalResearch.Discrete.Paths.Fan
