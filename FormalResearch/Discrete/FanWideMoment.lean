import FormalResearch.Discrete.FanWideTrace

/-!
# A sharp power-mean bound on the final low contribution

Only rows strictly below density can enter this sum. In particular
one whole label is unavailable even with arbitrary product laws.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {u v x m : ℝ} {d h k : ℕ}

theorem wide_amgm (hd : 0 < d) (hh : 0 < h) (p : 0 ≤ u) (l : 0 ≤ v) :
    ((d:ℝ)+h)*u^h*v^d ≤ d*v^(d+h)+h*u^(d+h) := by
  rcases p.eq_or_lt with a|a
  · rw [← a,zero_pow hh.ne',mul_zero,zero_mul]; positivity
  rcases l.eq_or_lt with b|b
  · rw [← b,zero_pow hd.ne',mul_zero]; positivity
  have y := mul_pos (pow_pos a h) (pow_pos b d)
  have f (t : ℝ) (z : 0 < t) :
      u^h*v^d*((d+h:ℕ)*log t - (h*log u + d*log v)) ≤ t^(d+h) - u^h*v^d := by
    have g := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (div_pos (pow_pos z (d+h)) y)) y.le
    rw [log_div (pow_pos z _).ne' y.ne',log_mul (pow_pos a _).ne' (pow_pos b _).ne',
      log_pow,log_pow,log_pow,mul_sub _ (_ / _),mul_div_cancel₀ _ y.ne',mul_one] at g
    exact g
  have r := mul_le_mul_of_nonneg_left (f u a) (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  have s := mul_le_mul_of_nonneg_left (f v b) (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  rw [Nat.cast_add] at r s
  linarith only [r,s]

theorem wide_line (hd : 0 < d) (hh : 0 < h) (p : 0 ≤ u) (l : 0 ≤ v)
    (n : 0 ≤ x) (t : x ≤ v^d) :
    ((d:ℝ)+h)*u^h*x ≤ d*(x*v^h)+h*u^(d+h) := by
  rcases le_total 0 (((d:ℝ)+h)*u^h-d*v^h) with a|a
  · have g := wide_amgm hd hh p l
    rw [pow_add v] at g
    linarith only [g,mul_le_mul_of_nonneg_left t a]
  linarith only [mul_nonpos_of_nonpos_of_nonneg a n,
    mul_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h) (pow_nonneg p (d+h))]

theorem wide_moment {V : Type} {S : Finset V} {q f : V → ℝ}
    (hd : 0 < d) (hh : 0 < h) (p : 0 ≤ u) (l : ∀ i, 0 ≤ q i)
    (n : ∀ i, 0 ≤ f i) (t : ∀ i, f i ≤ q i ^ d) (c : (S.card:ℝ) ≤ m)
    (a : ∑ i ∈ S, f i = m*u^d) :
    m*u^(d+h) ≤ ∑ i ∈ S, f i * q i ^ h := by
  have r := sum_le_sum (s:=S) (fun i _ => wide_line hd hh p (l i) (n i) (t i))
  rw [← mul_sum,a,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at r
  have b := mul_le_mul_of_nonneg_right c (mul_nonneg (Nat.cast_nonneg h : (0:ℝ) ≤ h)
    (pow_nonneg p (d+h)))
  rw [pow_add] at r b ⊢
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  linarith only [r,b]

end FormalResearch.Discrete.Paths.Fan
