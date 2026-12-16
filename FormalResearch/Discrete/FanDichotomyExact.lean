import FormalResearch.Discrete.FanDichotomyUpper

/-!
# An exact test for arbitrary moving densities on two labels
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem dichotomy_necessary (r : ClusterRows A U W J i j)
    (hp : 0 < P) (c : 1 ≤ C) (h : FiniteAt A 2 P C) :
    dichotomyScore U.card W.card P ≤ 16*C^2 := by
  rcases le_total P (1/2) with l|l
  · obtain ⟨t,ht⟩ := r.nonempty
    have y : parents A t = U := cluster_repeats r t ht
    have f : parents A j = W := by simp [r.rows,r.separate]
    obtain ⟨a,b⟩ := cluster_shared r
    rw [← y,← f]
    exact dichotomy_lower (i:=i) (by rw [y]; exact a) (by rw [f]; exact b) hp l c h
  exact (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith only [l]))
    (pow_nonneg hp.le _)).trans (by positivity)

variable {ι : Type} {m n : ι → ℕ} {ρ : ι → ℝ}

/-- No lower bound away from zero, or separation from the transition
at one half, is required of the moving densities. -/
theorem dichotomy_iff (hd : 1 ≤ d) (s : ∀ k, m k ≤ n k) (pos : ∀ k, 0 < ρ k) :
    (∃ C : ℝ, ∀ k, FiniteAt (clusterPattern d (m k) (n k)) 2 (ρ k) C) ↔
      ∃ K : ℝ, ∀ k, dichotomyScore (m k+1) (n k+1) (ρ k) ≤ K := by
  constructor
  · rintro ⟨C,f⟩
    refine ⟨16*(max 1 C)^2,?_⟩
    intro k
    obtain ⟨_,i,j⟩ := cluster_sizes d (m k) (n k)
    rw [← i,← j]
    exact dichotomy_necessary (cluster_shape hd (s k)) (pos k)
      (le_max_left _ _) (phase_weaken (f k) le_rfl (le_max_right _ _))
  rintro ⟨K,f⟩
  let B := max 64 (16*K)
  refine ⟨128*(2*B^d),?_⟩
  intro k
  obtain ⟨len,i,j⟩ := cluster_sizes d (m k) (n k)
  have t : dichotomyScore (clusterU d (m k) (n k)).card (clusterW d (m k) (n k)).card
      (ρ k) ≤ B/16 := by
    rw [i,j]
    linarith only [f k,show 16*K ≤ B from le_max_right _ _]
  intro V _ size p R e
  have u := dichotomy_upper (cluster_shape hd (s k)) (pos k) (le_max_left _ _) t size p R e
  rw [len] at u
  exact u

end FormalResearch.Discrete.Paths.Fan
