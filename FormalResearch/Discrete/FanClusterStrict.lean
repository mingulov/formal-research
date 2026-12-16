import FormalResearch.Discrete.FanClusterFamily

/-!
# Strict descent of the critical bases
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x : ℝ}

/-- Successive critical bases decrease strictly from d = 2 onward. -/
theorem cluster_next (hd : 2 ≤ d) (nx : 1 < x) (g : 1 ≤ x^d*clusterBound d) :
    1 < x^(d+1)*clusterBound (d+1) := by
  by_cases a : d = 2
  · subst d
    have y : 2 ≤ x := by
      norm_num [clusterBound] at g
      nlinarith only [nx,g]
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) y 3
    norm_num [clusterBound]
    linarith
  let P := 1/(d:ℝ)
  let h := 1-P
  have np : 0 < P := (cluster_density_pos hd).1
  have t : P < h := by
    have u : (2:ℝ) < d := by exact_mod_cast (show 2 < d by omega)
    have v : P < 1/2 := one_div_lt_one_div_of_lt (by norm_num) u
    unfold h
    linarith only [v]
  have nh := np.trans t
  have n : 0 < x := by linarith only [nx]
  have w : 1 < x*h := by
    by_contra! k
    have u := pow_le_one₀ (n:=d) (mul_nonneg n.le nh.le) k
    rw [mul_pow,show h^d = h*h^(d-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega)]] at u
    have e := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right t (pow_pos nh (d-1))) (pow_pos n d)
    exact (not_lt_of_ge u) (g.trans_lt e)
  have b := cluster_max (show 2 ≤ d+1 by omega) np.le nh.le
    (show P+h ≤ 1 by unfold h; linarith)
  rw [Nat.add_sub_cancel,one_pow,one_mul] at b
  have v : clusterBound d * h ≤ clusterBound (d+1) := by
    change P * h^(d-1) * h ≤ _
    rwa [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
  refine lt_of_lt_of_le (lt_of_lt_of_le w (le_mul_of_one_le_left
    (mul_nonneg n.le nh.le) g)) ?_
  rw [pow_succ,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left v (by positivity)

theorem cluster_smaller (k₁ : 2 ≤ k) (k₂ : k < d) (nx : 1 < x)
    (g : x^d*clusterBound d ≤ 1) : x^k*clusterBound k < 1 := by
  by_contra! a
  have v (m : ℕ) (h : k < m) : 1 < x^m*clusterBound m := by
    induction m with
    | zero => omega
    | succ m ih =>
      apply cluster_next (by omega) nx
      rcases eq_or_lt_of_le (show k ≤ m by omega) with e|l
      · rwa [← e]
      exact (ih l).le
  exact (not_lt_of_ge g) (v d k₂)

theorem cluster_two (g : x^2*clusterBound 2 < 1) : x < 2 := by
  norm_num [clusterBound] at g
  nlinarith only [g]

end FormalResearch.Discrete.Paths.Fan
