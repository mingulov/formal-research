import FormalResearch.Discrete.FanJointCurve

/-!
# Comparing disjoint blocks of powers

The quotient of a later drop by the earlier drop is strictly increasing
on the unit interval. The proof sums strict comparisons of adjacent
increments, without differentiating a quotient near its endpoints.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

theorem joint_atom (hk : d < k) (p : 0 < x) (t : x < q) (l : q < 1) :
    (x^k-x^(k+1))*(q^d-q^(d+1)) < (q^k-q^(k+1))*(x^d-x^(d+1)) := by
  have n := p.trans t
  have f : x^k*q^d < q^k*x^d := by
    have r := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ t p.le (by omega : k-d ≠ 0))
      (mul_pos (pow_pos p d) (pow_pos n d))
    rw [show x^k = x^(k-d)*x^d by rw [← pow_add,Nat.sub_add_cancel hk.le],
        show q^k = q^(k-d)*q^d by rw [← pow_add,Nat.sub_add_cancel hk.le]]
    linarith only [r]
  have z := mul_lt_mul_of_pos_right f
    (mul_pos (sub_pos.mpr (t.trans l)) (sub_pos.mpr l))
  simp only [pow_succ]
  linarith only [z]

theorem joint_prefix {m : ℕ} (hd : m < d) (hk : d ≤ k) (p : 0 < x) (t : x < q) (l : q < 1) :
    (x^k-x^(k+1))*(q^m-q^d) < (q^k-q^(k+1))*(x^m-x^d) := by
  induction d, hd using Nat.le_induction with
  | base => exact joint_atom (by omega : m < k) p t l
  | succ d h ih =>
    linarith only [ih (by omega),joint_atom (by omega : d < k) p t l]

theorem joint_window {m : ℕ} (hd : m < d) (hk : d < k) (p : 0 < x) (t : x < q) (l : q < 1) :
    (x^d-x^k)*(q^m-q^d) < (q^d-q^k)*(x^m-x^d) := by
  induction k, hk using Nat.le_induction with
  | base => exact joint_prefix hd le_rfl p t l
  | succ k h ih => linarith only [ih,joint_prefix hd (by omega : d ≤ k) p t l]

theorem joint_odds (hd : 2 ≤ d) (hk : d < k) (p : 0 < x) (t : x < q) (l : q < 1) :
    (x^d-x^k)*(q-q^d) < (q^d-q^k)*(x-x^d) := by
  simpa only [pow_one] using joint_window (by omega : 1 < d) hk p t l

theorem joint_root (hd : 2 ≤ d) (hk : d < k) (n : 0 < q)
    (p : 0 < x) (h : x ≤ q^d-q^k) : ∃ y : ℝ, 0 < y ∧ y ≤ q ∧ y^d-y^k = x := by
  have f : Continuous (fun z : ℝ => z^d-z^k) := by fun_prop
  have a : (0:ℝ)^d-0^k ≤ x := by
    rw [zero_pow (by omega : d ≠ 0),zero_pow (by omega : k ≠ 0),sub_zero]
    exact p.le
  obtain ⟨y,⟨v,u⟩,e⟩ := intermediate_value_Icc n.le f.continuousOn ⟨a,h⟩
  refine ⟨y,v.lt_of_ne ?_,u,e⟩
  intro w
  dsimp only at e
  rw [← w,zero_pow (by omega : d ≠ 0),zero_pow (by omega : k ≠ 0),sub_zero] at e
  exact p.ne e

end FormalResearch.Discrete.Paths.Fan
