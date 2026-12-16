import FormalResearch.Discrete.FanGameMatrices

/-!
# A uniform matrix cannot replace arbitrary priors under an alphabet cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m n copies : ℕ → ℕ}

theorem game_matrices_eventual (hp : 0 < P) (pl : P < 1) (M : ℕ)
    (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (l : Tendsto m atTop atTop) :
    ∀ᶠ k in atTop, ∀ {V : Type} [Fintype V] [Nonempty V], Fintype.card V ≤ M →
      ∀ R, Paths.density (gamePrior V) R = P →
        Spread (clusterPattern (copies k) (m k) (n k)) (gamePrior V) R 1 := by
  have f := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le pl).const_mul (M:ℝ)
  rw [mul_zero] at f
  obtain ⟨N,b⟩ := eventually_atTop.mp (f.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)))
  filter_upwards [l.eventually_ge_atTop N] with k u
  intro V _ _ size R e
  refine game_square_unit (cluster_shape (hd k) (s k)) hp size e ?_
  rw [(cluster_sizes (copies k) (m k) (n k)).2.1]
  exact b _ (by omega)

def gameLong (k : ℕ) := (k+1)*2^(k+1)

/-- The real-weight obstruction already uses three letters, although at
each fixed cap every unweighted square eventually has a unit sampler. -/
theorem game_contrast (hd : ∀ k, 1 ≤ copies k) :
    gameProducts id gameLong copies (1/2) ∧
    ¬ ∃ C : ℝ, ∀ k, FiniteAt (clusterPattern (copies k) k (gameLong k)) 3 (1/2) C := by
  have s (k) : id k ≤ gameLong k :=
    (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (by positivity))
  constructor
  · apply game_matrix_sufficient (by norm_num : (0:ℝ)<1/2) (by norm_num) hd s
    intro a _
    exact ⟨copies a,fun k v => by rw [show k = a from v];exact min_le_left _ _⟩
  rintro ⟨D,g⟩
  obtain ⟨K,_,v⟩ := game_long hd s (by norm_num : (0:ℝ)<1/2) le_rfl ⟨D,g⟩
  obtain ⟨k,b⟩ := exists_nat_gt K
  have u : ((gameLong k:ℝ)+1)*(1/2)^(k+1) ≤ K := v k
  have w : (gameLong k:ℝ)*(1/2)^(k+1) = k+1 := by
    unfold gameLong
    push_cast
    rw [mul_assoc,← mul_pow]
    norm_num
  linarith only [w,b,u,show (0:ℝ) ≤ (1/2:ℝ)^(k+1) by positivity]

end FormalResearch.Discrete.Paths.Fan
