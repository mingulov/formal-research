import FormalResearch.Discrete.FanClusterExample

/-!
# Escape from every fixed cap at the critical rate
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

theorem cluster_critical (hd : 2 ≤ d) : ∃ x : ℝ, 1 < x ∧ x^d*clusterBound d = 1 := by
  obtain ⟨n,l⟩ := cluster_density_pos hd
  have p : 0 < 1-1/(d:ℝ) := by linarith
  have u : 0 < clusterBound d := mul_pos n (pow_pos p _)
  have v : clusterBound d < 1 := (mul_le_of_le_one_right n.le
    (pow_le_one₀ (n:=d-1) p.le (by linarith))).trans_lt (by linarith)
  obtain ⟨q,_,a,b,c,_⟩ := overlap_root (show 1 ≤ d by omega) u v
  refine ⟨q⁻¹,(one_lt_inv₀ a).mpr b,?_⟩
  rw [inv_pow,c,inv_mul_cancel₀ u.ne']

def clusterWidth (x : ℝ) (m : ℕ) := m + ⌊x^(m+1)⌋₊

theorem cluster_width (nx : 1 < x) (m : ℕ) :
    m ≤ clusterWidth x m ∧ x^(m+1) ≤ (clusterWidth x m:ℝ)+1 ∧
      (clusterWidth x m:ℝ)+1 ≤ (1+(x-1)⁻¹)*x^(m+1) := by
  have w := sub_pos.mpr nx
  have n : 0 < x := by linarith
  have s := one_add_mul_le_pow (by linarith only [nx] : -2 ≤ x-1) (m+1)
  rw [show 1+(x-1)=x by ring] at s
  have y : (m:ℝ)+1 ≤ (x-1)⁻¹ * x^(m+1) := by
    rw [le_inv_mul_iff₀ w]
    push_cast at s
    linarith only [s]
  unfold clusterWidth
  push_cast
  refine ⟨Nat.le_add_right _ _,?_,?_⟩
  · linarith only [Nat.lt_floor_add_one (x^(m+1)),Nat.cast_nonneg (α:=ℝ) m]
  linarith only [y,Nat.floor_le (show 0 ≤ x^(m+1) by positivity)]

theorem cluster_escape (hd : 2 ≤ d) (nx : 1 < x) (g : x^d*clusterBound d = 1)
    (C : ℝ) : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n → x^(m+1) ≤ (n:ℝ)+1 →
      ¬ AtDensity (clusterPattern d m n) (1/d) C := by
  obtain ⟨q,K,l,u,_,t⟩ := cluster_necessary hd C
  have lt : q < x := lt_of_not_ge fun s => by
    have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans nx.le) s d) (show 0 ≤ clusterBound d by
        unfold clusterBound
        exact mul_nonneg (cluster_density_pos hd).1.le
          (pow_nonneg (by linarith only [(cluster_density_pos hd).2]) _))
    linarith only [w,g,u]
  have v : 0 < x := by linarith
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ q/x from div_nonneg (zero_le_one.trans l.le) v.le)
    ((div_lt_one v).mpr lt)
  have a := b.const_mul (K*(q/x))
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with m hm
  intro n s y f
  have r := cluster_shape (show 1 ≤ d by omega) s
  obtain ⟨len,i,j⟩ := cluster_sizes d m n
  have w := t _ _ _ _ _ _ f (cluster_repeats r) len
    (show parents (clusterPattern d m n) (.inl none) = clusterW d m n by
      rw [r.rows]; simp [r.separate]) (cluster_shared r).1 (cluster_shared r).2
  rw [i,j] at w
  push_cast at w
  change K*(q/x)*(q/x)^m < 1 at hm
  rw [mul_assoc,← pow_succ',div_pow,← mul_div_assoc,div_lt_one (pow_pos v _)] at hm
  exact hm.not_ge (y.trans w)

end FormalResearch.Discrete.Paths.Fan
