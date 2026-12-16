import FormalResearch.Discrete.FanMesaCommon

/-!
# Comparing both denominator losses with the same bill
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t s x y z g H B T N R Z F : ℝ}

def mesaConstant (a : ℕ) (s : ℝ) := max 1 (max ((1/s)^a) (mesaLoss a/s))

theorem mesa_scale (a : ℕ) (p : 0 < s) (k : 1 ≤ C)
    (i : s^a*Z ≤ C) : Z ≤ mesaConstant a s*C := by
  have b : Z ≤ (1/s)^a*C := by
    rw [div_pow,one_pow,one_div,le_inv_mul_iff₀ (pow_pos p _)]
    exact i
  exact b.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (zero_le_one.trans k))

theorem mesa_divide (a : ℕ) (p : 0 < s) (k : 1 ≤ C)
    (q : 0 < D) (r : s*T ≤ C*D) (i : D*Z ≤ mesaLoss a*T) :
    Z ≤ mesaConstant a s*C := by
  have lp : 0 ≤ mesaLoss a := by unfold mesaLoss;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans k))
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ q
  linarith only [mul_le_mul_of_nonneg_left r lp,mul_le_mul_of_nonneg_right i p.le]

theorem mesa_low (_v : 2 ≤ a) (o : 1 ≤ C) (up : 0 < u) (h : u ≤ 1)
    (p : 0 < s) (q : s ≤ 1) (g' : 0 < g)
    (d' : D=(1+g/u)^d)
    (j : min (z^a) (min ((mesaBase m u y/(1+g))^d) ((2/(1+g/u))^d)) ≤ C)
    (r : s^a*Z ≤ z^a) (t : s*T ≤ mesaBase m u y ^ d)
    (i : D*Z ≤ mesaLoss a*T) (k : D*Z ≤ mesaLoss a*2^d) :
    Z ≤ mesaConstant a s*C := by
  have l := zero_lt_one.trans_le o
  have dp : 0 < D := by rw [d'];positivity
  rcases min_le_iff.mp j with b|b
  · exact mesa_scale a p o (r.trans b)
  rcases min_le_iff.mp b with c|c
  · rw [div_pow,div_le_iff₀ (by positivity)] at c
    have n : (1+g)^d ≤ D := by
      rw [d']
      exact pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (le_div_self g'.le up h)) _
    exact mesa_divide a p o dp
      (t.trans (c.trans (mul_le_mul_of_nonneg_left n l.le))) i
  rw [div_pow,← d',div_le_iff₀ dp] at c
  exact mesa_divide a p o dp ((mul_le_of_le_one_left (by positivity) q).trans c) k

end FormalResearch.Discrete.Paths.Fan
