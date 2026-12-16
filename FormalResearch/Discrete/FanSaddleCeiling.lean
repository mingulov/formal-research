import FormalResearch.Discrete.FanSaddleClose

/-!
# Saturated and very unbalanced price regimes
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

theorem saddle_ceiling (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m' : m+1=2^U.card) (d : (gaugeIndex W.card)^U.card ≤ D) :
    SpreadAt A (m+2) (1/2) (cuspConstant U.card m*D) := by
  have s : 4 ≤ 2^U.card :=
    (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) a)
  have k : 3 ≤ m := by omega
  have t : 1 ≤ W.card := card_pos.mpr ⟨_,(cluster_shared r).2⟩
  have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have v : (1:ℝ) ≤ U.card := by exact_mod_cast (show 1 ≤ U.card by omega)
  have i : 1 ≤ 2*(m:ℝ)^2*U.card :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ h)) v
  have b : cuspLevel U.card W.card m ≤ gaugeIndex W.card :=
    saddle_index (le_max_left _ _) (max_le (by exact_mod_cast t)
      (div_le_self (by positivity) i))
  have n : 0 ≤ cuspLevel U.card W.card m :=
    zero_le_one.trans (cusp_level k a r.size rfl).1
  intro V _ size p R e
  refine spread_enlarge ((cusp_exact r a k m' rfl).1 size p R e) ?_
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ n b _).trans d)
    (by unfold cuspConstant cuspD cuspK;positivity)

theorem saddle_cheap (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m' : m+1=2^U.card) (h : u=(1/2)^U.card)
    (l : gaugeIndex W.card ≤ D) (p : 0 < P) (k : P ≤ u/4) (t : (u/P)^J.card=D) :
    SpreadAt A (m+2) (1/2) (ridgeConstant U.card (u/4)*D) := by
  have g : 0 < u := by rw [h];positivity
  have n : 2*(u/4)+((2:ℝ)^U.card-1)*u+u/4 ≤ 1 := by
    have z := rim_power U.card
    push_cast at z
    rw [h]
    linarith only [z,show (0:ℝ)<(1/2)^U.card by positivity]
  have s : ridgeRate ((1/2)^U.card) (u/4) u (gaugeIndex W.card) J.card ≤ D := by
    rw [ridgeRate,← h,div_self g.ne',one_pow,mul_one]
    exact max_le ((pow_le_pow_left₀ (div_pos g (p.trans_le k)).le
      (div_le_div_of_nonneg_left g.le p k) _).trans_eq t) l
  intro V _ size p R e
  have j : Fintype.card V ≤ 2^U.card+1 := by omega
  refine spread_enlarge (ridge_upper r a (by positivity : 0 < u/4) le_rfl
    (show u/4+u/4 ≤ u by linarith only [g]) h.le n j p R e) ?_
  exact mul_le_mul_of_nonneg_left s (by
    unfold ridgeConstant ridgeBill ridgeAlpha
    positivity)

end FormalResearch.Discrete.Paths.Fan
