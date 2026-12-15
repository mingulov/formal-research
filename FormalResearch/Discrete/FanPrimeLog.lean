import FormalResearch.Discrete.FanTestThreshold
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic

/-!
# A small-base primitive-prime argument

We only need 3^n + 2^n. Hold the two-part c of n fixed
and invert on divisors of the odd part. The total log error
from all the normalized factors is less than two.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open Finset Real ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {a b c d h j k m n p q r s t u : ℕ}

def plusTerm (n : ℕ) := 3^n + 2^n

theorem plus_pos (n : ℕ) : 0 < plusTerm n := by unfold plusTerm; positivity

theorem plus_log (n : ℕ) :
    log (plusTerm n) = n*log 3 + log (1+(2/3:ℝ)^n) := by
  have t : (plusTerm n:ℝ) = 3^n * (1+(2/3:ℝ)^n) := by
    unfold plusTerm
    push_cast
    rw [div_pow,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  rw [t,log_mul (by positivity) (by positivity),log_pow]

def mobLog (c m : ℕ) :=
  ∑ j ∈ m.divisors, (μ (m/j) : ℝ) * log (plusTerm (c*j))

theorem mob_count (u : 0 < m) :
    (∑ j ∈ m.divisors, (μ (m/j) : ℝ) * j) = m.totient := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun d j => (μ d:ℝ)*j)]
  apply (sum_eq_iff_sum_mul_moebius_eq (f:=fun d => (d.totient:ℝ))
    (g:=fun j => (j:ℝ))).mp _ m u
  intro j _
  exact_mod_cast Nat.sum_totient j

theorem mob_error (z : 0 < c) (d j : ℕ) :
    -(2/3:ℝ)^j ≤ (μ d:ℝ) * log (1+(2/3:ℝ)^(c*j)) := by
  have p : 0 < (2/3:ℝ)^j := by positivity
  have g : 0 ≤ log (1+(2/3:ℝ)^(c*j)) := log_nonneg (by simp; positivity)
  have f : log (1+(2/3:ℝ)^(c*j)) ≤ (2/3:ℝ)^j := by
    refine le_trans (log_le_sub_one_of_pos (by positivity)) ?_
    rw [add_sub_cancel_left]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  rcases moebius_eq_or d with t|t|t <;> rw [t] <;> push_cast <;> linarith

theorem two_thirds_sum (m : ℕ) : (∑ j ∈ m.divisors, (2/3:ℝ)^j) < 2 := by
  have h : m.divisors ⊆ (range (m+1)).erase 0 := by
    intro j a
    obtain ⟨d,n⟩ := Nat.mem_divisors.mp a
    exact mem_erase.mpr ⟨(Nat.pos_of_dvd_of_pos d (by omega)).ne',
      mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_of_dvd (by omega) d))⟩
  refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)) ?_
  rw [sum_erase_eq_sub (mem_range.mpr (by omega : 0 < m+1)),pow_zero,
    geom_sum_eq (by norm_num : (2/3:ℝ) ≠ 1)]
  rw [show ((2/3:ℝ)^(m+1)-1)/(2/3-1)-1 = 2-3*(2/3:ℝ)^(m+1) by ring]
  exact sub_lt_self _ (by positivity)

theorem mob_lower (z : 0 < c) (u : 0 < m) : c*(m.totient:ℝ) - 2 < mobLog c m := by
  have f := sum_le_sum (s:=m.divisors) (fun d _ => mob_error z (m/d) d)
  rw [sum_neg_distrib] at f
  have b := two_thirds_sum m
  have v : (1:ℝ) < log 3 := (lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_three
  have a : (0:ℝ) < c*(m.totient:ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr
    (Nat.totient_pos.mpr u))
  have g : mobLog c m = c*log 3*(m.totient:ℝ) +
      ∑ j ∈ m.divisors, (μ (m/j):ℝ)*log (1+(2/3:ℝ)^(c*j)) := by
    rw [← mob_count u,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [plus_log,Nat.cast_mul]
    ring
  rw [g]
  linarith only [mul_lt_mul_of_pos_left v a,b,f]
end FormalResearch.Discrete.Paths.Fan
