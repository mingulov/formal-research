import FormalResearch.Discrete.FanGameLow

/-!
# Finitely many exceptional short widths above one half
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M : ℕ}

theorem game_high_copies (q : 1/2 < P) (m : 1 ≤ M) (t : ℕ) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I]
      (A : Pattern 2 I E) (U W J : Finset I) (i j : I),
        ClusterRows A U W J i j → J.card ≤ t → SpreadAt A M P C := by
  have g : ∀ᶠ C : ℝ in atTop, ∀ d : Fin (t+1), ∀ {I E : Type} [Fintype I] [DecidableEq I]
      (A : Pattern 2 I E) (U W J : Finset I) (i j : I),
        ClusterRows A U W J i j → J.card = d.val → SpreadAt A M P C := by
    apply eventually_all.mpr
    intro d
    obtain ⟨K,v⟩ := aperture_tail_upper d.val q m
    filter_upwards [eventually_ge_atTop K] with C b
    intro I E _ _ A U W J i j r l V _ size p R e
    exact spread_enlarge (v A U W J i j M r l le_rfl le_rfl size p R e) b
  obtain ⟨C,h⟩ := g.exists
  exact ⟨C,fun A U W J i j r l => h ⟨_,Nat.lt_succ_of_le l⟩ A U W J i j r rfl⟩

theorem game_high_free (q : 1/2 < P) (pl : P < 1) (m : 1 ≤ M) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j → 2 ≤ U.card →
        P*P^U.card ≤ 2*P-1 → SpreadAt A M P C := by
  have hp : 0 < P := by linarith
  obtain ⟨N,t⟩ := exists_nat_gt (spreadReserve M/((P-1/2)/2))
  have g : ∀ᶠ C : ℝ in atTop, ∀ a : Fin (N+1), 2 ≤ a.val → P*P^a.val ≤ 2*P-1 →
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
        (U W J : Finset I) (i j : I), ClusterRows A U W J i j →
          U.card = a.val → SpreadAt A M P C := by
    apply eventually_all.mpr
    intro a
    by_cases h : 2 ≤ a.val ∧ P*P^a.val ≤ 2*P-1
    · obtain ⟨K,v⟩ := game_upper M hp pl h.1 h.2
      filter_upwards [eventually_ge_atTop K] with C b
      intro _ _ I E _ _ A U W J i j r l V _ size p R e
      exact spread_enlarge (v A U W J i j r l size p R e) b
    exact Eventually.of_forall fun _ l u => (h ⟨l,u⟩).elim
  obtain ⟨C,h⟩ := g.exists
  refine ⟨max C (exp (2*spreadReserve M+1+1/(P-1/2)+8*M)),?_⟩
  intro I E _ _ A U W J i j r l u V _ size p R e
  rcases le_total U.card N with a|a
  · exact spread_enlarge (h ⟨_,Nat.lt_succ_of_le a⟩ l u A U W J i j r rfl size p R e)
      (le_max_left _ _)
  have b : spreadReserve M/U.card ≤ (P-1/2)/2 := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by linarith)).mp (t.le.trans (by exact_mod_cast a))
  exact spread_enlarge (spread_above r q le_rfl pl e size m l b) (le_max_right _ _)

theorem game_high (q : 1/2 < P) (pl : P < 1) (m : 1 ≤ M) (t : ℕ) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j →
        (U.card = 1 → J.card ≤ t) →
        (2*P-1 < P*P^U.card → min J.card (W.card-1) ≤ t) → SpreadAt A M P C := by
  obtain ⟨C,f⟩ := game_high_copies q m t
  obtain ⟨D,g⟩ := game_high_free q pl m
  let B := exp ((2*((t:ℝ)+1)+1)*(2*M)+t+1)
  refine ⟨max C (max D B),?_⟩
  intro I E _ _ A U W J i j r l u V _ size p R e
  rcases le_or_gt J.card t with d|d
  · exact spread_enlarge (f _ _ _ _ _ _ r d size p R e) (le_max_left _ _)
  have a : 2 ≤ U.card := by
    have h := card_pos.mpr (show U.Nonempty from ⟨i,(cluster_shared r).1⟩)
    omega
  rcases le_or_gt (P*P^U.card) (2*P-1) with b|b
  · exact spread_enlarge (g _ _ _ _ _ _ r a b size p R e)
      ((le_max_left _ _).trans (le_max_right _ _))
  have v : (W.card:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast (show W.card ≤ t+1 by have := u b;omega)
  exact spread_enlarge (spread_short r (by linarith : 0 < P) pl e size v (Nat.cast_nonneg t) (by omega))
    ((le_max_right _ _).trans (le_max_right _ _))

end FormalResearch.Discrete.Paths.Fan
