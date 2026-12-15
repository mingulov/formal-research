import FormalResearch.Discrete.FanJumpPeak

/-!
# Scaling the number of tags

With q=T/C, round q^(−d) up to an integer. The d-star is free,
and the excess from rounding at k is at most q^k.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {C T S d k : ℕ} {u q y : ℝ}

def jumpTest (u q : ℝ) (d k : ℕ) :=
  1-u+u^k + (q^(k-d)+q^k)

def jumpTags (q : ℝ) (d : ℕ) := ⌈(q⁻¹)^d⌉₊

theorem jump_tags (x : 0 < q) (hk : d ≤ k) :
    1 ≤ (jumpTags q d:ℝ) * q^d ∧
    (jumpTags q d:ℝ) * q^k ≤ q^(k-d)+q^k ∧
    (jumpTags q d:ℝ)+1 ≤ (q⁻¹)^d+2 := by
  have b := (Nat.ceil_lt_add_one (pow_nonneg (inv_nonneg.mpr x.le) d)).le
  unfold jumpTags
  refine ⟨?_,?_,by linarith only [b]⟩
  · have a := mul_le_mul_of_nonneg_right (Nat.le_ceil ((q⁻¹)^d)) (pow_nonneg x.le d)
    rw [inv_pow]
    rwa [inv_pow,inv_mul_cancel₀ (pow_pos x _).ne'] at a
  refine (mul_le_mul_of_nonneg_right b (pow_nonneg x.le k)).trans_eq ?_
  rw [add_mul,one_mul,inv_pow,inv_mul_eq_div]
  congr 1
  rw [div_eq_iff (pow_pos x _).ne',← pow_add,Nat.sub_add_cancel hk]

end FormalResearch.Discrete.Paths.Fan
