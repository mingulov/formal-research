import FormalResearch.Discrete.FanGameHigh

/-!
# Necessary conditions when a factor is allowed to depend on the alphabet cap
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

/-- The cap is fixed before choosing the factor. It may be arbitrarily
large, but a single factor for all caps is not requested. -/
def gameEvery (m n copies : ι → ℕ) (P : ℝ) :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ k, FiniteAt (clusterPattern (copies k) (m k) (n k)) M P C

def gameIndependent (m n copies : ι → ℕ) (P : ℝ) :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ k, SpreadAt (clusterPattern (copies k) (m k) (n k)) M P C

def gameRates (m n copies : ι → ℕ) (P : ℝ) :=
  (∃ t : ℕ, ∀ k, m k = 0 → copies k ≤ t) ∧
  (P ≤ 1/2 → ∃ K : ℝ, 1 ≤ K ∧ ∀ k, ((n k:ℝ)+1)*P^(m k+1) ≤ K) ∧
  (1/2 < P → ∃ t : ℕ, ∀ k, 2*P-1 < P*P^(m k+1) → min (copies k) (n k) ≤ t)

theorem game_singles (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : 0 < P) (pl : P < 1) (h : gameEvery m n copies P) :
    ∃ t : ℕ, ∀ k, m k = 0 → copies k ≤ t := by
  obtain ⟨C,g⟩ := h 2
  let K := max 1 C
  refine ⟨⌈8*K^2/(1-P)⌉₊,?_⟩
  intro k u
  obtain ⟨len,a,_⟩ := cluster_sizes (copies k) (m k) (n k)
  have b := spread_one_cost (cluster_shape (hd k) (s k)) (by omega) hp
    (show 1 ≤ K from le_max_left _ _) (phase_weaken (g k) le_rfl (le_max_right _ _))
  rw [len] at b
  exact_mod_cast ((le_div_iff₀ (sub_pos.mpr pl)).mpr b).trans (Nat.le_ceil _)

theorem game_long_bound (r : ClusterRows A U W J i j)
    (hp : 0 < P) (q : P ≤ 1/2) (c : 1 ≤ C)
    (v : 0 < δ) (l : δ ≤ 1/16) (z : C*δ ≤ 1/8)
    (h : FiniteAt A 3 P C) : (W.card:ℝ)*P^U.card ≤ 4*C/(δ*P/2*δ) := by
  obtain ⟨t,b⟩ := r.nonempty
  have a := cluster_repeats r t b
  have f : parents A j = W := by rw [r.rows,if_neg r.separate,if_pos rfl]
  have d : 1 ≤ (parents A t ∩ parents A j).card := by rw [a,f,r.shared,card_singleton]
  have g := phase_plain hp q c v l z h d
  rwa [a,f] at g

theorem game_long (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (hp : 0 < P) (q : P ≤ 1/2)
    (h : ∃ D : ℝ, ∀ k, FiniteAt (clusterPattern (copies k) (m k) (n k)) 3 P D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k, ((n k:ℝ)+1)*P^(m k+1) ≤ K := by
  obtain ⟨D,g⟩ := h
  let C := max 1 D
  have c : 1 ≤ C := le_max_left _ _
  let δ := 1/(16*C)
  have v : 0 < δ := by unfold δ; positivity
  have l : δ ≤ 1/16 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (le_mul_of_one_le_right (by norm_num) c)
  have z : C*δ ≤ 1/8 := by
    unfold δ
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [c]
  refine ⟨max 1 (4*C/(δ*P/2*δ)),le_max_left _ _,?_⟩
  intro k
  have r := cluster_shape (hd k) (s k)
  obtain ⟨_,u,o⟩ := cluster_sizes (copies k) (m k) (n k)
  have i := game_long_bound r hp q c v l z (phase_weaken (g k) le_rfl (le_max_right _ _))
  rw [u,o,Nat.cast_add,Nat.cast_one] at i
  exact i.trans (le_max_right _ _)

end FormalResearch.Discrete.Paths.Fan
