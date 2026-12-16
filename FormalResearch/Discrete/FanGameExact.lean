import FormalResearch.Discrete.FanGameRates

/-!
# The full fixed-density test with both widths and multiplicity varying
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

theorem game_both (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : 0 < P) (pl : P < 1) (q : 1/2 < P) (h : gameEvery m n copies P) :
    ∃ t : ℕ, ∀ k, 2*P-1 < P*P^(m k+1) → min (copies k) (n k) ≤ t := by
  have g := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le pl
  obtain ⟨N,w⟩ := eventually_atTop.mp
    (g.eventually (ge_mem_nhds (by linarith only [q] : 0 < 2*P-1)))
  have f : ∀ᶠ t : ℕ in atTop, ∀ a : Fin N, 2*P-1 < P*P^(a.val+1) →
      ∀ k, m k = a.val → min (copies k) (n k) ≤ t := by
    apply eventually_all.mpr
    intro a
    by_cases l : 2*P-1 < P*P^(a.val+1)
    swap
    · exact Eventually.of_forall fun _ x => (l x).elim
    obtain ⟨M,K,y,z⟩ := game_adversary hp pl (Nat.succ_pos a.val) l
    obtain ⟨C,c⟩ := h M
    obtain ⟨r,v⟩ := pow_unbounded_of_one_lt ((M:ℝ)^2*C) y
    filter_upwards [eventually_ge_atTop r] with t b
    intro _ k j
    obtain ⟨d,u,o⟩ := cluster_sizes (copies k) (m k) (n k)
    have i := z _ _ _ _ _ _ C (cluster_shape (hd k) (s k)) (by omega) (c k)
    rw [d,o,Nat.add_sub_cancel] at i
    exact le_trans (le_of_not_gt fun n => v.not_ge
      ((pow_le_pow_right₀ y.le n.le).trans i)) b
  obtain ⟨t,x⟩ := f.exists
  refine ⟨t,?_⟩
  intro k l
  have b : m k < N := by
    by_contra! e
    exact l.not_ge (by rw [← pow_succ']; exact w _ (by omega))
  exact x ⟨_,b⟩ l k rfl

theorem game_required (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : 0 < P) (pl : P < 1) (h : gameEvery m n copies P) : gameRates m n copies P :=
  ⟨game_singles hd s hp pl h,fun q => game_long hd s hp q (h 3),fun q => game_both hd s hp pl q h⟩

theorem game_sufficient (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : 0 < P) (pl : P < 1) (h : gameRates m n copies P) : gameIndependent m n copies P := by
  obtain ⟨⟨t,a⟩,b,c⟩ := h
  intro M
  rcases le_or_gt P (1/2) with q|q
  · obtain ⟨K,g,f⟩ := b q
    obtain ⟨C,u⟩ := game_low hp pl (Nat.succ_pos M) g t
    refine ⟨C,?_⟩
    intro k V _ size p R e
    obtain ⟨d,v,w⟩ := cluster_sizes (copies k) (m k) (n k)
    exact u _ _ _ _ _ _ (cluster_shape (hd k) (s k))
      (fun n => d.le.trans (a k (by omega))) (by rw [v,w,Nat.cast_add,Nat.cast_one];exact f k)
      (size.trans (Nat.le_succ M)) p R e
  obtain ⟨r,g⟩ := c q
  obtain ⟨C,u⟩ := game_high q pl (Nat.succ_pos M) (max t r)
  refine ⟨C,?_⟩
  intro k V _ size p R e
  obtain ⟨d,v,w⟩ := cluster_sizes (copies k) (m k) (n k)
  refine u _ _ _ _ _ _ (cluster_shape (hd k) (s k)) ?_ ?_
    (size.trans (Nat.le_succ M)) p R e
  · exact fun n => d.le.trans ((a k (by omega)).trans (le_max_left _ _))
  rw [v,w,d,Nat.add_sub_cancel]
  exact fun n => (g k n).trans (le_max_right _ _)

theorem game_iff (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : 0 < P) (pl : P < 1) : gameEvery m n copies P ↔ gameRates m n copies P := by
  refine ⟨game_required hd s hp pl,?_⟩
  intro h M
  obtain ⟨C,g⟩ := game_sufficient hd s hp pl h M
  refine ⟨C,?_⟩
  intro k V _ size p R e
  exact spread_atomic (g k size p R e)

theorem game_independent_iff (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : 0 < P) (pl : P < 1) : gameIndependent m n copies P ↔ gameRates m n copies P := by
  refine ⟨?_,game_sufficient hd s hp pl⟩
  intro h
  apply game_required hd s hp pl
  intro M
  obtain ⟨C,g⟩ := h M
  refine ⟨C,?_⟩
  intro k V _ size p R e
  exact spread_atomic (g k size p R e)

end FormalResearch.Discrete.Paths.Fan
