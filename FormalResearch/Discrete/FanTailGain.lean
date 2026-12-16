import FormalResearch.Discrete.FanTailSecond

/-!
# The doubling gain beats every irregular competitor

Measure a relative defect u in the residual low mass.
The condition below absorbs the finite second-degree
normalizer rather than comparing only limiting prices.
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

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



def widthRoom (x : ℝ) (d : ℕ) (u : ℝ) :=
  0 ≤ u ∧ u ≤ 1 ∧ u ≤ (d:ℝ)/x^3 ∧
  1+(x-1)*(widthQ x^d)^2 < (1+u)*(1-widthQ x^d)

theorem second_power (v : 2 ≤ x) (t : u ≤ (d:ℝ)/x^3) :
    secondQ x ^ d * (1+u) ≤ widthQ x ^ d := by
  obtain ⟨a,b⟩ := second_factor v
  have n : 0 < x := by linarith
  have m := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/x^3 by
    exact le_trans (by norm_num) (by positivity : 0 ≤ 1/x^3)) d
  rw [← mul_div_assoc,mul_one] at m
  have g := pow_le_pow_left₀ (mul_nonneg a (by positivity)) b d
  rw [mul_pow] at g
  exact le_trans (mul_le_mul_of_nonneg_left ((add_le_add_right t 1).trans m)
    (pow_nonneg a _)) g

theorem width_gain (v : 2 ≤ x) (r : widthRoom x d u) :
    1+(x-1)*widthQ x ^ d / (1+u) < widthBound x d / widthBound x (2*d) := by
  obtain ⟨z,l,_,r⟩ := r
  let a := widthQ x ^ d
  change 1+(x-1)*a^2 < (1+u)*(1-a) at r
  have p := pow_pos (width_log v).1 d
  have f : 0 < x-1 := by linarith
  have n : 0 < x := by linarith
  have t : 0 < a := p
  have h : a < 1/2 := by
    have e : 0 < 1-a := pos_of_mul_pos_right (by
      linarith only [r,show 0 ≤ (x-1)*a^2 by positivity] :
      0 < (1+u)*(1-a)) (by positivity)
    have g := mul_le_mul_of_nonneg_right l e.le
    linarith only [r,g,show 0 ≤ (x-1)*a^2 by positivity]
  have s : 1+(x-1)*a ≤ widthTop x := by
    unfold widthTop
    field_simp
    linarith only [mul_lt_mul_of_pos_left h (mul_pos n f),
      mul_le_mul_of_nonneg_left v f.le]
  have b : 0 < widthBound x (2*d) := zero_lt_one.trans_le (widthBound_one (by linarith) _)
  rw [lt_div_iff₀ b]
  have g : widthBound x (2*d) ≤ 1+(x-1)*a^2 := by
    unfold widthBound
    rw [mul_comm 2 d,pow_mul]
    exact min_le_right _ _
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left g
    (by change 0 ≤ 1+(x-1)*a/(1+u); positivity)) ?_
  change (1+(x-1)*a/(1+u)) * _ < min (widthTop x) (1+(x-1)*a)
  rw [min_eq_right s]
  field_simp
  linarith only [mul_lt_mul_of_pos_left r (mul_pos f t)]
end FormalResearch.Discrete.Paths.Fan
