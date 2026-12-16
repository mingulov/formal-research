import FormalResearch.Discrete.FanForestShape

/-!
# The scalar density switch is a single crossing

The chord comparison is strict below a contact point. Bernoulli
bounds on opposite sides isolate its root to a short interval.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}


def overlapProfile (d : ℕ) (v : ℝ) := (1+v)*(1-v^2)^(d-1)

theorem overlap_strict (hd : 2 ≤ d) (xp : 0 < x) (xl : x < 1)
    (h : 1 ≤ overlapProfile d x) (yp : 0 < y) (t : y < x) :
    1 < overlapProfile d y := by
  apply lt_of_le_of_lt (threshold_left xp xl h yp.le t.le)
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀
    (by nlinarith only [mul_lt_mul_of_pos_right t yp])
    (by nlinarith only [mul_le_of_le_one_left yp.le xl.le,t,xl])
    (by omega : d-1 ≠ 0)) (by positivity)

theorem overlap_low (hd : 2 ≤ d) : 1 < overlapProfile d (1/d) := by
  have t : (2:ℝ) ≤ d := by exact_mod_cast hd
  have k : (0:ℝ) < d := by linarith
  have n : (0:ℝ) < 1/d := by positivity
  have b : (1:ℝ)/d < 1 := (div_lt_one k).mpr (by linarith)
  have f := one_add_mul_le_pow (a:=-((1:ℝ)/d)^2) (by nlinarith) (d-1)
  rw [← sub_eq_add_neg,Nat.cast_sub (by omega),Nat.cast_one] at f
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1+(1:ℝ)/d))
  field_simp
  nlinarith

theorem overlap_high (hd : 2 ≤ d) (xp : 0 < x) (xl : x < 1) (h : 1 ≤ overlapProfile d x) :
    (d-1:ℝ)*x < 1 := by
  have a := one_add_mul_le_pow (a:=x^2) (by nlinarith) (d-1)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at a
  have b : (1-x^2)*(1+x^2) < 1 := by nlinarith [sq_pos_of_pos (sq_pos_of_pos xp)]
  have t := pow_lt_one₀ (mul_nonneg (by nlinarith : 0 ≤ 1-x^2)
    (by positivity : 0 ≤ 1+x^2)) b (by omega : d-1 ≠ 0)
  rw [mul_pow] at t
  have w := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1+x^2)^(d-1))
  rw [overlapProfile,mul_assoc,one_mul] at w
  apply lt_of_mul_lt_mul_right _ xp.le
  linarith only [a,w,mul_lt_mul_of_pos_left t (by positivity : 0 < 1+x)]
end FormalResearch.Discrete.Paths.Fan
