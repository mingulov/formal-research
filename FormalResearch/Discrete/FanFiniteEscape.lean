import FormalResearch.Discrete.FanFiniteNecessary

/-!
# Pointwise obstruction on the upper side of the critical density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x t : ℝ}

theorem finite_bound_pos (ht : 1 < t) (d : ℕ) : 0 < finiteBound d t := by
  unfold finiteBound
  positivity

theorem finite_critical (ht : 1 < t) (hd : 1 ≤ d) :
    ∃ x : ℝ, 1 < x ∧ x^d*finiteBound d t = 1 := by
  have h : 0 < 1+t := by linarith
  have u := finite_bound_pos ht d
  have v : finiteBound d t < 1 := finite_bound_lt hd ht (by positivity)
    ((div_lt_one h).mpr (by linarith)) (by rw [← mul_div_assoc,div_le_one h]; linarith)
  obtain ⟨q,_,a,b,c,_⟩ := overlap_root hd u v
  refine ⟨q⁻¹,(one_lt_inv₀ a).mpr b,?_⟩
  rw [inv_pow,c,inv_mul_cancel₀ u.ne']

theorem finite_escape (hd : 1 ≤ d) (ht : 1 < t)
    (nx : 1 < x) (g : 1 ≤ x^d*finiteBound d t) (c : 0 ≤ C)
    (p : 1/(1+t) < P) (pl : P < 1)
    (v : t*P ≤ 1) (w : C*(P+t*P-1) ≤ P/8) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n → x^(m+1) ≤ (n:ℝ)+1 →
      ¬ FiniteAt (clusterPattern d m n) (3*finiteSize t (m+1)) P C := by
  obtain ⟨q,K,l,u,_,t'⟩ := finite_density_test hd ht c p pl v w
  have lt : q < x := lt_of_not_ge fun s => by
    have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans nx.le) s d) (finite_bound_pos ht d).le
    linarith only [y,g,u]
  have px : 0 < x := by linarith
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ q/x from div_nonneg (zero_le_one.trans l.le) px.le)
    ((div_lt_one px).mpr lt)
  have a := b.const_mul (K*(q/x))
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with m hm
  intro n s y f
  have r := cluster_shape hd s
  obtain ⟨len,i,j⟩ := cluster_sizes d m n
  have z := t' _ _ _ _ _ _ (by rw [i]; exact f) (cluster_repeats r) len
    (show parents (clusterPattern d m n) (.inl none) = clusterW d m n by
      rw [r.rows]; simp [r.separate]) (cluster_shared r).1 (cluster_shared r).2
  rw [i,j] at z
  push_cast at z
  change K*(q/x)*(q/x)^m < 1 at hm
  rw [mul_assoc,← pow_succ',div_pow,← mul_div_assoc,div_lt_one (pow_pos px _)] at hm
  exact hm.not_ge (y.trans z)

end FormalResearch.Discrete.Paths.Fan
