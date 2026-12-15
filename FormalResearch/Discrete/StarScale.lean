import FormalResearch.Discrete.StarMeasured

/-!
# Trading logarithmically many copies for the color loss

The threshold is strict at every length. A single exponent in the
polynomial order bound will work simultaneously at all lengths.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable {s : ℝ} {Q K L : ℕ}

def speed (d : ℕ) (s : ℝ) := (clockFactor^d * (9:ℝ)^s)⁻¹

theorem speed_gt (hs : s < d*clockExcess) : 1 < speed d s := by
  have pos := clockFactor_pos
  have h : clockFactor^d * (9:ℝ)^s < 1 := by
    apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_rpow (by norm_num),Real.log_one]
    rw [clockExcess,← mul_div_assoc,lt_div_iff₀ (Real.log_pos (by norm_num))] at hs
    linarith
  rw [speed,← one_div,lt_div_iff₀ (by positivity),one_mul]
  exact h

theorem copy_threshold (r : ℕ) (hs : 0 ≤ s) :
    ∃ L : ℕ, ∀ Q : ℕ, 2 ≤ Q →
      4*(Q:ℝ)^r*(2*(Q:ℝ))^s ≤ (Q:ℝ)^L := by
  obtain ⟨t,ht⟩ := exists_nat_gt s
  refine ⟨2+r+2*t,fun Q hQ => ?_⟩
  have a : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  rw [pow_add,pow_add,pow_mul]
  have z : (2*(Q:ℝ))^s ≤ ((Q:ℝ)^2)^t := by
    refine (Real.rpow_le_rpow (by positivity : 0 ≤ 2*(Q:ℝ))
      (show 2*(Q:ℝ) ≤ (Q:ℝ)^2 by nlinarith) hs).trans ?_
    rw [← Real.rpow_natCast ((Q:ℝ)^2) t]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) ht.le
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
    z (by positivity) (by positivity)

theorem covered (hQ : 2 ≤ Q) (h : 1 < speed d s)
    (L : ℕ) (A B : ℕ) (ha : (9:ℝ)*K ≤ speed d s ^ A)
    (hb : speed d s ≤ (2:ℝ)^B) :
    ∃ q : ℕ, (Q:ℝ)^L < speed d s ^ q ∧ (9*K)^q ≤ Q^((L+B)*A) := by
  have a : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  obtain ⟨i,hi,lo⟩ := exists_nat_pow_near (one_le_pow₀ (n:=L) (show (1:ℝ) ≤ Q by linarith)) h
  refine ⟨i+1,lo,?_⟩
  have eq : speed d s ^ (i+1) ≤ (Q:ℝ)^(L+B) := by
    rw [pow_succ,pow_add]
    exact mul_le_mul hi (hb.trans (pow_le_pow_left₀ (by norm_num) a _))
      (by linarith) (by positivity)
  have out := (pow_le_pow_left₀ (by positivity) ha (i+1)).trans
    ((show (speed d s ^ A)^(i+1) = (speed d s ^ (i+1))^A by
      rw [← pow_mul,← pow_mul,Nat.mul_comm]).trans_le
      (pow_le_pow_left₀ (pow_nonneg (by linarith) _) eq _))
  rw [← pow_mul] at out
  exact_mod_cast out

theorem clock_margin {Q : ℝ} (hQ : 0 < Q)
    (ht : 4*Q^r*(2*Q)^s < speed d s ^ q) :
    2*Q^r*(clockFactor^d)^q * (Q*(9:ℝ)^q)^s < (1/2:ℝ)*(1/2:ℝ)^s := by
  have pos := clockFactor_pos
  rw [speed,inv_pow,← one_div,lt_div_iff₀ (by positivity),
    Real.mul_rpow (by positivity) hQ.le,mul_pow] at ht
  have e : ((9:ℝ)^q)^s = ((9:ℝ)^s)^q := by
    rw [← Real.rpow_natCast_mul (by positivity),mul_comm,Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  rw [Real.mul_rpow hQ.le (by positivity),e,
    Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow]
  have z : (1/2:ℝ)*(1/(2:ℝ)^s) = 1/(2*(2:ℝ)^s) := by field_simp
  rw [z,lt_div_iff₀ (by positivity)]
  linarith only [ht]

theorem color_margin {x L : ℝ} (hx : 1/2 ≤ x) (hL : 0 < L)
    {n : ℕ} (hxn : 1/2 ≤ x ^ n) (hs : 0 ≤ s)
    (ht : 2*L^r*(clockFactor^d)^q * (L*(9:ℝ)^q)^s < (1/2:ℝ)*(1/2:ℝ)^s) :
    2*L^r*(clockFactor^d)^q / (L*(9:ℝ)^q)^n < (x/(L*(9:ℝ)^q))^((n:ℝ)+s) := by
  have xp : 0 < x := by linarith
  have t := ht.trans_le (mul_le_mul hxn (Real.rpow_le_rpow (by norm_num) hx hs)
    (by positivity) (by positivity))
  rw [Real.div_rpow xp.le (by positivity),Real.rpow_add xp,Real.rpow_natCast,
    Real.rpow_add (by positivity),Real.rpow_natCast,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right t
    (show 0 < (L*(9:ℝ)^q)^n by positivity)]

end FormalResearch.Discrete.Tight.Star
