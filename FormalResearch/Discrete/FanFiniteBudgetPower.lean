import FormalResearch.Discrete.FanFiniteMoment

/-!
# Paying for a diagonal on the later labels at the exact rate
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x : ℝ}

def finiteBill (d : ℕ) (t x K : ℝ) := max 1 ((16*K*x)^d*(3*t)^(d-1))

theorem finite_budget_rate (hp : 0 < P) (ht : 1 ≤ t) (nx : 1 < x)
    (kc : 1 ≤ K) (ha : 1 ≤ a) (z : (P*x)^d*t^(d-1) ≤ 1) :
    (16*K*x^a*P^(a-1))^d*(3*t^a)^(d-1) ≤ finiteBill d t x K := by
  have y := pow_le_one₀ (by positivity : 0 ≤ (P*x)^d*t^(d-1)) z (n:=a-1)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (by positivity : 0 ≤ (16*K*x)^d*(3*t)^(d-1)) y)
  have a₁ : x^a = x*x^(a-1) := by rw [← pow_succ',Nat.sub_add_cancel ha]
  have a₂ : t^a = t*t^(a-1) := by rw [← pow_succ',Nat.sub_add_cancel ha]
  rw [a₁,a₂]
  simp only [mul_pow,← pow_mul]
  ring

theorem finite_budget_power (q : Law V) (H : V → Prop) (hd : 1 ≤ d)
    (hp : 0 < P) (ht : 1 ≤ t) (nx : 1 < x) (kc : 1 ≤ K) (ha : 1 ≤ a)
    (vb : 1 ≤ b) (g : P/(16*b) ≤ q.mass H) (bnd : (b:ℝ) ≤ K*x^a)
    (size : (Fintype.card V:ℝ) ≤ 3*t^a) (z : (P*x)^d*t^(d-1) ≤ 1) :
    (P^a)^d ≤ finiteBill d t x K * finitePower q H d := by
  have n := q.mass_nonneg H
  have y : P ≤ 16*K*x^a*q.mass H := by
    have t := (div_le_iff₀ (by positivity)).mp g
    linarith only [t,mul_le_mul_of_nonneg_right bnd n]
  have w : P^a ≤ 16*K*x^a*P^(a-1)*q.mass H := by
    rw [show P^a = P*P^(a-1) by rw [← pow_succ',Nat.sub_add_cancel ha]]
    linarith only [mul_le_mul_of_nonneg_right y (pow_nonneg hp.le (a-1))]
  refine le_trans (pow_le_pow_left₀ (pow_nonneg hp.le _) w d) ?_
  rw [mul_pow]
  have c := (finite_power_floor q H hd).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) size (d-1))
      (finite_power_nn q H d))
  refine le_trans (mul_le_mul_of_nonneg_left c (by positivity)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (finite_budget_rate hp ht nx kc ha z) (finite_power_nn ..)

end FormalResearch.Discrete.Paths.Fan
