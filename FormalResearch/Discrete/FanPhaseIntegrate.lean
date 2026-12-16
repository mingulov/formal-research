import FormalResearch.Discrete.FanPhaseOccupancy

/-!
# The trimmed-grid obstruction at a prescribed density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {ε t : ℝ}

theorem phase_cost_average (w : Law Bool) (q : Law (Fin 3)) (S J : Finset I)
    (ne : J.Nonempty) (g : w.p true ≤ γ)
    (gap : (S.card:ℝ)/m ≤ (γ-w.p true)*w.p true^(J.card-1))
    (hp : 0 < P) (hn : 0 ≤ h) (ht : 1 < t) (gt : γ*t ≤ 1)
    (f : h*γ^2*t ≤ P) (y : (m:ℝ) ≤ t^S.card) :
    (iid (Fin m × Fin m) w).av (fun z => phaseCost z q S J h P) ≤
      2*((m:ℝ)*(q.p 0 * ((1+J.card:ℝ)/m))^J.card) := by
  unfold phaseCost
  rw [Law.av_add,two_mul]
  have nn := div_nonneg hn hp.le
  apply add_le_add
  · exact phase_charge_average w q ∅ J ne g
      (by simp only [card_empty,Nat.cast_zero,zero_div]
          exact mul_nonneg (sub_nonneg.mpr g) (pow_nonneg (w.nn _) _))
      nn (fun _ a b => phase_one a b)
  exact phase_charge_average w q S J ne g gap nn (fun _ _ b =>
    phase_many hp hn ((w.nn _).trans g) ht gt f y b)

theorem phase_integrate (r : Repeats A U J) (ne : J.Nonempty) (s : S ⊆ U)
    (hj : parents A j = W) (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P) (pl : P ≤ 1)
    (hn : 0 ≤ h) (hh : h ≤ 1) (o : P+h-1 = δ*P) (e : 0 < ε)
    (c : 0 ≤ C) (k : C*δ ≤ 1/8) (n : 0 ≤ β) (b : β ≤ 1/2) (z : 2*β ≤ δ*P)
    (v : FiniteAt A (3*m) P C) (a : 4*C ≤ (W.card:ℝ)*(β*ε))
    (an : 0 ≤ α) (al : α ≤ 1) (ag : α ≤ γ) (ha : h*α = P*(1+2*ε))
    (gap : (S.card:ℝ)/m ≤ (γ-α)*α^(J.card-1))
    (ht : 1 < t) (gt : γ*t ≤ 1) (f : h*γ^2*t ≤ P) (y : (m:ℝ) ≤ t^S.card) :
    P*ε ≤ (2*C/P^(U.card*J.card)) * (2*((m:ℝ)*(β*((1+J.card:ℝ)/m))^J.card)) := by
  let w := coin α an al
  let q := overlapLater β n (show β ≤ 1 by linarith)
  have l := (iid (Fin m × Fin m) w).av_le (phase_weight r ne s hj hi hw hp pl hn hh o e
    c k n b z v a)
  rw [Law.av_sub,Law.av_const,Law.av_scale,finite_mean_average,Law.av_scale] at l
  have a : w.p true = α := rfl
  rw [a,ha,show P*(1+2*ε)-P*(1+ε)=P*ε by ring] at l
  exact l.trans (mul_le_mul_of_nonneg_left
    (phase_cost_average w q S J ne ag gap hp hn ht gt f y) (by positivity))

end FormalResearch.Discrete.Paths.Fan
