import FormalResearch.Discrete.FanIIDValue

/-!
# Uniform error control in the exponential model

The error only needs a first moment. A second power of the
sum is absorbed by the exponentially decreasing payoff.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


def totalLoss (s d : ℕ) (P : ℝ) := s * scaleLoss d P

theorem exp_bern (n : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (e : 1-y ≤ x) :
    1-n*y^2 ≤ x^n * exp (n*y) := by
  have a : 1-y^2 ≤ x * exp y := calc
    _ = (1-y)*(y+1) := by ring
    _ ≤ _ := mul_le_mul e (add_one_le_exp y) (by positivity) hx
  rw [exp_nat_mul,← mul_pow]
  have z : 0 ≤ x * exp y := by positivity
  have t := tangent (show (0:ℝ) ≤ 1 by norm_num) z n
  rw [one_pow,one_pow,mul_one] at t
  linarith only [t,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem cost_exp (s d : ℕ) (hp : 0 < P) (pl : P ≤ 1) :
    1-totalLoss s d P*(1-P) ≤ (P^s)^d * exp (totalLoss s d P) ∧
    (P^s)^d * exp (totalLoss s d P) ≤ 1 := by
  have e : totalLoss s d P = ((s*d:ℕ):ℝ)*(1-P) := by
    rw [totalLoss,scaleLoss,Nat.cast_mul,mul_assoc]
  rw [e,← pow_mul]
  constructor
  · rw [mul_assoc,← sq]
    exact exp_bern _ hp.le (sub_nonneg.mpr pl) (by linarith)
  rw [← le_div_iff₀ (exp_pos _),one_div,← exp_neg,← mul_neg,exp_nat_mul]
  exact pow_le_pow_left₀ hp.le (by linarith only [add_one_le_exp (-(1-P))]) _

theorem payoff_decay (h : 0 ≤ L) (n : 0 ≤ x) : payoff L x * x ≤ L+1 := by
  rcases le_total x L with a|a
  · exact (mul_le_of_le_one_left n (min_le_left _ _)).trans (by linarith)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) n).trans ?_
  rw [← neg_sub x,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  have g : 1 ≤ exp (x-L) := one_le_exp_iff.mpr (by linarith)
  linarith only [add_one_le_exp (x-L),mul_le_mul_of_nonneg_right g h]

theorem exp_transfer (hd : 2 ≤ d) (h : 0 ≤ L) (n : 0 ≤ x)
    (a₀ : 0 ≤ a) (b₀ : 0 < b) (e : 1-x/d ≤ a)
    (c : b^d*exp L ≤ 1) :
    payoff L x - (L+1)/d * x ≤ clip d (a/b) := by
  have dp : (0:ℝ) < d := by positivity
  have y := exp_bern d a₀ (div_nonneg n dp.le) e
  rw [mul_div_cancel₀ _ dp.ne',show (d:ℝ)*(x/d)^2 = x^2/d by field_simp] at y
  have z := mul_le_mul_of_nonneg_right (payoff_decay h n) (div_nonneg n dp.le)
  have pay := payoff_nn L x
  have r : payoff L x - (L+1)/d * x ≤ payoff L x * (1-x^2/d) := by
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z]
  have k : payoff L x * exp x ≤ exp L :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans_eq
      (by rw [← exp_add,sub_add_cancel])
  have last : payoff L x - (L+1)/d * x ≤ (a/b)^d := by
    refine r.trans ((mul_le_mul_of_nonneg_left y pay).trans ?_)
    rw [div_pow,le_div_iff₀ (pow_pos b₀ d)]
    calc
      _ = a^d*(b^d*(payoff L x*exp x)) := by ring
      _ ≤ a^d*(b^d*exp L) := by gcongr
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg a₀ _) c
  refine le_min ?_ last
  rcases le_total 1 (a/b) with t|t
  · exact (sub_le_self _ (by positivity)).trans ((min_le_left _ _).trans t)
  have l := pow_le_pow_of_le_one (div_nonneg a₀ b₀.le) t (by omega : 1 ≤ d)
  rw [pow_one] at l
  exact last.trans l

end FormalResearch.Discrete.Paths.Fan
