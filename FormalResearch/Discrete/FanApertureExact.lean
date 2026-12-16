import FormalResearch.Discrete.FanApertureHigh

/-!
# A fixed-density transition for independent sampling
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

/-- The unbounded-cap transition for fixed d. Inputs m,n mean widths m+1,n+1.
At density exactly 1/2 the long width still enters the answer. -/
theorem aperture_iff (hd : 1 ≤ d) (hp : 0 < P) (pl : P < 1)
    (s : ∀ k, m k ≤ n k) (l : ∀ k, 3 ≤ N k) :
    (∃ C : ℝ, ∀ k, SpreadAt (clusterPattern d (m k) (n k)) (N k) P C) ↔
      ∃ K : ℝ, 1 ≤ K ∧ ∀ k, apertureScore P (m k+1) (n k+1) (N k) ≤ K := by
  constructor
  · rintro ⟨C,f⟩
    obtain ⟨K,nk,h⟩ := aperture_necessary hp pl (le_max_left 1 C)
    refine ⟨K,nk,?_⟩
    intro k
    have b := h _ _ _ _ _ _ _ (cluster_shape hd (s k)) (l k)
      (fun size p R e => spread_enlarge (f k size p R e) (le_max_right _ _))
    obtain ⟨_,u,w⟩ := cluster_sizes d (m k) (n k)
    rwa [u,w] at b
  rintro ⟨K,nk,h⟩
  obtain ⟨C,g⟩ := aperture_sufficient d hp pl nk
  refine ⟨C,?_⟩
  intro k
  obtain ⟨len,u,w⟩ := cluster_sizes d (m k) (n k)
  exact g _ _ _ _ _ _ _ (cluster_shape hd (s k)) len (by rw [u,w]; exact h k)

end FormalResearch.Discrete.Paths.Fan
