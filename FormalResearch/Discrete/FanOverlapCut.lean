import FormalResearch.Discrete.FanOverlapLower

/-!
# A common column threshold controls every partial pin
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

/-- A good column for width n may fall O(1/n) below the mean. -/
def overlapCut (θ P : ℝ) (n : ℕ) (d : ℝ) := P * (1-θ/n) ≤ d

variable {d : ℝ}

theorem overlap_base (n : 1 ≤ a) (w : 0 < θ) (l : θ ≤ 1/2) :
    0 < 1-θ/a := by
  have g : (1:ℝ) ≤ a := by exact_mod_cast n
  linarith only [l, div_le_self w.le g]

theorem overlap_positive (n : 1 ≤ a) (w : 0 < θ) (l : θ ≤ 1/2)
    (p : 0 < P) (d₁ : overlapCut θ P a d) : 0 < d :=
  (mul_pos p (overlap_base n w l)).trans_le d₁

theorem overlap_relax (n : 1 ≤ a) (h : a ≤ b) (w : 0 < θ)
    (p : 0 < P) (d₁ : overlapCut θ P b d) : overlapCut θ P a d := by
  have u : (0:ℝ) < a := by positivity
  have q := div_le_div_of_nonneg_left w.le u (show (a:ℝ) ≤ b by exact_mod_cast h)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left q 1) p.le).trans d₁

theorem overlap_half (n : 1 ≤ a) (w : 0 < θ) (l : θ ≤ 1/2)
    (k₁ : k ≤ a) : 1 ≤ 2 * (1-θ/a)^k := by
  have v := overlap_base n w l
  have u : (0:ℝ) < a := by positivity
  have g := one_add_mul_le_pow (show -2 ≤ -(θ/a) by linarith) a
  rw [← sub_eq_add_neg,mul_neg,mul_div_cancel₀ _ u.ne'] at g
  have z := pow_le_pow_of_le_one v.le (sub_le_self _ (by positivity)) k₁
  linarith only [l,g,z]

theorem overlap_power (n : 1 ≤ a) (w : 0 < θ) (l : θ ≤ 1/2) (p : 0 < P)
    (d₁ : overlapCut θ P a d) (k₁ : k ≤ a) : P^k ≤ 2*d^k := by
  have g := pow_le_pow_left₀ (mul_pos p (overlap_base n w l)).le d₁ k
  rw [mul_pow] at g
  linarith only [g,mul_le_mul_of_nonneg_left (overlap_half n w l k₁) (pow_nonneg p.le k)]

theorem overlap_shift (n : 1 ≤ a) (w : 0 < θ) (l : θ ≤ 1/2) (p : 0 < P)
    (d₁ : overlapCut θ P a d) (k₁ : k ≤ t) (t₁ : t ≤ a) :
    P^k * d^(t-k) ≤ 2*d^t := by
  have r := overlap_power n w l p d₁ (k₁.trans t₁)
  refine (mul_le_mul_of_nonneg_right r
    (pow_nonneg (overlap_positive n w l p d₁).le _)).trans_eq ?_
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le k₁]

end FormalResearch.Discrete.Paths.Fan
