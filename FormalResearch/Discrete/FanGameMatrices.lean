import FormalResearch.Discrete.FanGameLift

/-!
# Unweighted matrices: only fixed subcritical widths matter
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n copies : ι → ℕ}

theorem game_matrix_sufficient (hp : 0 < P) (pl : P < 1)
    (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (h : gameMatrixRates m n copies P) : gameProducts m n copies P := by
  intro M
  have f := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le pl).const_mul (M:ℝ)
  rw [mul_zero] at f
  obtain ⟨N,b⟩ := eventually_atTop.mp (f.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1)))
  have g : ∀ᶠ C : ℝ in atTop, ∀ a : Fin N,
      ∀ k, m k = a.val → ∀ {V : Type} [Fintype V] [Nonempty V],
        Fintype.card V ≤ M → ∀ R, Paths.density (gamePrior V) R = P →
          Spread (clusterPattern (copies k) (m k) (n k)) (gamePrior V) R C := by
    apply eventually_all.mpr
    intro a
    rcases lt_or_ge (2*P-1) (P*P^(a.val+1)) with l|l
    · obtain ⟨t,u⟩ := h a l
      filter_upwards [eventually_ge_atTop (exp ((2*(t:ℝ)+3)*M))] with C v
      intro k j V _ _ size R e
      obtain ⟨len,_,w⟩ := cluster_sizes (copies k) (m k) (n k)
      exact spread_enlarge (game_square_limited (cluster_shape (hd k) (s k)) hp size e
        (t:=t) (by rw [len,w,Nat.add_sub_cancel];exact u k j)) v
    have n' : 2 ≤ a.val+1 := by
      by_contra! x
      rw [show a.val+1=1 by omega,pow_one] at l
      linarith only [l,sq_pos_of_pos (sub_pos.mpr pl)]
    obtain ⟨K,z⟩ := game_upper M hp pl n' l
    filter_upwards [eventually_ge_atTop K] with C v
    intro k j V _ _ size R e
    have y := (cluster_sizes (copies k) (m k) (n k)).2.1
    exact spread_enlarge (z _ _ _ _ _ _ (cluster_shape (hd k) (s k))
      (by omega) size _ R e) v
  obtain ⟨C,t⟩ := g.exists
  refine ⟨max 1 C,?_⟩
  intro k V _ _ size R e
  rcases lt_or_ge (m k) N with y|y
  · exact spread_enlarge (t ⟨_,y⟩ k rfl size R e) (le_max_right _ _)
  have u := (cluster_sizes (copies k) (m k) (n k)).2.1
  exact spread_enlarge (game_square_unit (cluster_shape (hd k) (s k)) hp size e
    (by rw [u];exact b _ (by omega))) (le_max_left _ _)

theorem game_matrix_iff {ρ : ℚ} (hp : 0 < (ρ:ℝ)) (pl : (ρ:ℝ) < 1)
    (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k) :
    gameMatrices m n copies ρ ↔ gameMatrixRates m n copies ρ := by
  refine ⟨game_matrix_required hp pl hd s,?_⟩
  intro h M
  obtain ⟨C,g⟩ := game_matrix_sufficient hp pl hd s h M
  refine ⟨C,?_⟩
  intro k V _ _ size R e
  exact spread_atomic (g k size R e)

theorem game_products_iff {ρ : ℚ} (hp : 0 < (ρ:ℝ)) (pl : (ρ:ℝ) < 1)
    (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k) :
    gameProducts m n copies ρ ↔ gameMatrixRates m n copies ρ := by
  refine ⟨?_,game_matrix_sufficient hp pl hd s⟩
  intro h
  apply game_matrix_required hp pl hd s
  intro M
  obtain ⟨C,g⟩ := h M
  refine ⟨C,?_⟩
  intro k V _ _ size R e
  exact spread_atomic (g k size R e)

end FormalResearch.Discrete.Paths.Fan
