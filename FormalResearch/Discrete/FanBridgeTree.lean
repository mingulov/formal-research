import FormalResearch.Discrete.FanBridgeSum

/-!
# The central tree moment dominates the independent-edge baseline
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

theorem brush_log_tree {r D : ℝ} (hp : 0 < P) (u : 0 < r) (v : 0 < D) (n : ℕ) :
    ((n:ℝ)+2)*P^(n+1) ≤ r*D^n + P^(n+2)/r + (n:ℝ)*P^(n+2)/D := by
  have a := one_sub_inv_le_log_of_pos (div_pos u hp)
  have b := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos v hp))
    (Nat.cast_nonneg (α:=ℝ) n)
  have c := add_one_le_exp (log (r/P)+(n:ℝ)*log (D/P))
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (div_pos u hp),
    Real.exp_log (div_pos v hp)] at c
  rw [inv_div] at a b
  have z : (n:ℝ)+2 ≤ r/P*(D/P)^n + P/r + (n:ℝ)*(P/D) := by
    linarith only [a,b,c]
  refine (mul_le_mul_of_nonneg_right z (pow_nonneg hp.le (n+1))).trans_eq ?_
  rw [div_pow,show n+2 = n+1+1 by omega,pow_succ P (n+1),pow_succ P n]
  field_simp

theorem brush_reimburse (q : Law V) (f : V → ℝ) (a : 0 ≤ C) :
    q.av (fun x => C / f x * f x) ≤ C := by
  apply Law.av_bound
  intro x
  by_cases z : f x = 0
  · simpa [z] using a
  exact (div_mul_cancel₀ _ z).le

theorem brush_tree (hs : 2 ≤ s) (hp : 0 < P) (e : Paths.density p R = P) :
    P^(s+1) ≤ brushTotal s P p R (fun _ _ => 1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  rw [brush_sum_normal]
  simp only [one_mul,Nat.succ_sub_one]
  have m := brush_sum_le (p:=p) (R:=R)
    (f:=fun _ _ => ((n:ℝ)+2)*P^(n+1))
    (g:=fun x y => brushRow R (p 0) x * brushCol R (p 1) y ^ n +
      P^(n+2) / brushRow R (p 0) x + (n:ℝ)*P^(n+2) / brushCol R (p 1) y)
    (fun _ _ u v => brush_log_tree hp u v n)
  rw [brush_sum_const,e,brush_sum_add,brush_sum_add,
    brush_sum_left p R (fun x => P^(n+2) / brushRow R (p 0) x),
    brush_sum_right p R (fun y => (n:ℝ)*P^(n+2) / brushCol R (p 1) y),
    mul_assoc,← pow_succ] at m
  rw [show n+1+1 = n+2 by omega] at m
  rw [show n.succ+1 = n+2 by omega]
  linarith only [m,
    brush_reimburse (p 1) (brushRow R (p 0)) (C:=P^(n+2)) (by positivity),
    brush_reimburse (p 0) (brushCol R (p 1)) (C:=(n:ℝ)*P^(n+2)) (by positivity)]

end FormalResearch.Discrete.Paths.Fan
