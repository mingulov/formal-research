import FormalResearch.Discrete.FanCuspEdge

/-!
# Charging the short block or absorbing the long deficit
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

theorem cusp_charge (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    {x y : V} (f : R (sides x y)) (l : (1/2)^U.card ≤ brushRow R (p 0) x)
    (m : 1 ≤ z) (n : 1 ≤ s) (v : 1 ≤ t)
    (a : 1/2 ≤ z*(p 1).p x) (b : 1/2 ≤ s*brushCol R (p 1) y)
    (j' : (1/2)^W.card ≤ t*(p 0).p y) :
    Spread A p R (z^U.card*s^W.card*t) := by
  have g := game_point r (by norm_num) e f m n (le_refl 1) v a b (by rwa [one_mul]) j'
  rw [one_pow,one_mul] at g
  have h : 1 ≤ U.card := card_pos.mpr ⟨i,(cluster_shared r).1⟩
  refine spread_enlarge g ?_
  have a' := zero_lt_one.trans_le m
  have b' := zero_lt_one.trans_le v
  rw [show z^(U.card-1)*(s^(W.card-1)*z*t) =
      z^U.card*s^(W.card-1)*t by
    conv_rhs => lhs; lhs; rw [← Nat.sub_add_cancel h,pow_succ]
    ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ n (Nat.sub_le _ _)) (by positivity)) b'.le

theorem cusp_exp (p : 0 < τ) (v : τ ≤ 1/4) (l : 1 ≤ L)
    (g : 4*b*τ ≤ a*(1+log L)) (e : 1/2-τ ≤ y) :
    1/2 ≤ exp (4*τ)*y ∧ exp (4*τ)^b ≤ exp a * L^a := by
  constructor
  · apply spread_exp_cost (by linarith only [e,v])
    linarith only [e,mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left v p.le]
  rw [← exp_nat_mul,← exp_log (pow_pos (zero_lt_one.trans_le l) a),log_pow,
    ← exp_add,exp_le_exp]
  linarith only [g]

end FormalResearch.Discrete.Paths.Fan
