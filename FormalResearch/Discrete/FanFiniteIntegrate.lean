import FormalResearch.Discrete.FanFiniteScalar

/-!
# Eliminating the random table without a concentration estimate
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {ε u : ℝ}

theorem finite_integrate (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (pl : P ≤ 1)
    (hn : 0 ≤ h) (hh : h ≤ 1) (o : P+h-1 = δ*P) (e : 0 < ε)
    (c : 0 ≤ C) (k : C*δ ≤ 1/8) (n : 0 ≤ β) (b : β ≤ 1/2) (z : 2*β ≤ δ*P)
    (v : FiniteAt A (3*m) P C) (t : 4*C ≤ (W.card:ℝ)*(β*ε))
    (an : 0 ≤ α) (al : α ≤ 1) (ag : α ≤ γ) (ha : h*α = P*(1+2*ε))
    (gap : (U.card:ℝ)/m ≤ (γ-α)*α^(J.card-1)) :
    P*ε ≤ (2*C*h^U.card/P^(U.card*J.card+U.card)) *
      (β*(γ^U.card + (J.card:ℝ)/m))^J.card := by
  let w := coin α an al
  let q := overlapLater β n (show β ≤ 1 by linarith)
  have y := (iid (Fin m × Fin m) w).av_le (finite_weight r ne hj hi hw hp pl hn hh o e c k n b z v t)
  rw [Law.av_sub,Law.av_const,Law.av_scale,finite_mean_average,Law.av_scale] at y
  have a : w.p true = α := rfl
  rw [a,ha,show P*(1+2*ε)-P*(1+ε)=P*ε by ring] at y
  exact y.trans (mul_le_mul_of_nonneg_left (finite_chance_average w q U J ne ag gap)
    (by positivity))

theorem finite_load (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (pl : P ≤ 1)
    (hn : 0 ≤ h) (hh : h ≤ 1) (o : P+h-1 = δ*P) (e : 0 < ε)
    (c : 0 ≤ C) (k : C*δ ≤ 1/8) (y : 0 < u) (b : u ≤ 1/2) (z : 2*u ≤ δ*P)
    (v : FiniteAt A (3*m) P C)
    (an : 0 ≤ α) (al : α ≤ 1) (ag : α ≤ γ) (ha : h*α = P*(1+2*ε))
    (gap : (U.card:ℝ)/m ≤ (γ-α)*α^(J.card-1))
    (l : 1 ≤ 2*(m:ℝ)*γ^U.card) (q : 0 ≤ Q) (f : Q ≤ 1)
    (t : Q^J.card*h*γ^J.card ≤ P^(J.card+1))
    (s : 2*C*(u*(1+2*J.card))^J.card < P*ε) :
    (W.card:ℝ)*Q^U.card ≤ 4*C/(u*ε) := by
  rw [le_div_iff₀ (by positivity)]
  by_contra! bad
  have uq := mul_le_of_le_one_right y.le (pow_le_one₀ q f (n:=U.card))
  have a := finite_integrate r ne hj hi hw hp pl hn hh o e c k
    (mul_nonneg y.le (pow_nonneg q U.card)) (uq.trans b)
    (by linarith only [z,uq]) v (by linarith only [bad]) an al ag ha gap
  have i := finite_scalar (an.trans ag) l q y.le hn t
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at a
  have j := mul_lt_mul_of_pos_right s (pow_pos hp (U.card*J.card+U.card))
  linarith only [a,j,mul_le_mul_of_nonneg_left i (show 0 ≤ 2*C by positivity)]

end FormalResearch.Discrete.Paths.Fan
