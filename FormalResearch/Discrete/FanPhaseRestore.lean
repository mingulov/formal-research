import FormalResearch.Discrete.FanPhaseRich

/-!
# Recovery of unrestricted boundedness above the critical alphabet base
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ} {ι : Type} {m n N : ι → ℕ}

/-- At the unrestricted worst density the critical alphabet base is
d−1. Any strictly faster exponential cap recovers unrestricted joint
boundedness from testing this one density. -/
theorem phase_restore (hd : 2 ≤ d) (s : ∀ k, m k ≤ n k)
    (u : (d:ℝ)-1 < t) (v : ∀ k, 3*finiteSize t (m k+1) ≤ N k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern d (m k) (n k)) (N k) (1/d) C) ↔
      (∃ C : ℝ, ∀ k, Universal (clusterPattern d (m k) (n k)) C) := by
  obtain ⟨hp,pl⟩ := cluster_density_pos hd
  have c : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h : 1 < t := by linarith only [u,c]
  have l (k : ι) : 3 ≤ N k :=
    (show 3 ≤ 3*finiteSize t (m k+1) by have := (finite_size h (m k+1)).1; omega).trans (v k)
  have y : (1-1/(d:ℝ))/(1/(d:ℝ)) < t := by
    rw [div_div_eq_mul_div,div_one]
    have a : (0:ℝ) < d := by linarith only [c]
    rw [sub_mul,one_mul,one_div_mul_cancel a.ne']
    exact u
  constructor
  · intro f
    obtain ⟨x,K,nx,z,kc,g⟩ := (phase_rich_iff hd hp pl s l y v).mp f
    obtain ⟨C,b⟩ := cluster_sufficient hd nx kc z
    refine ⟨C,?_⟩
    intro k
    obtain ⟨len,i,j⟩ := cluster_sizes d (m k) (n k)
    refine b _ _ _ _ _ _ (cluster_shape (by omega) (s k)) len ?_
    rw [i,j]
    push_cast
    exact g k
  rintro ⟨C,f⟩
  refine ⟨C,?_⟩
  intro k V _ _ p R e
  exact at_density (f k) hp p R e

end FormalResearch.Discrete.Paths.Fan
