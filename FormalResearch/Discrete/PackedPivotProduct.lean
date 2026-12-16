import FormalResearch.Discrete.PackedPivotWeighted

/-!
# A product of two orbit rows, projected onto a translation coefficient
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]
  {h d m n a b : ℕ}

theorem pivot_exponent (p : h<80) (u : d≤16) (i : m∈Icc 1 80)
    (j : n=pivotMate (h+5*d) m) (r : a∈Icc 1 16) (t : b∈Icc 1 16)
    (x : 5*a≤m) (y : 5*b≤n) :
    80∣80-h+(m-5*a)+(n-5*b) ↔ b=pivotDual d a := by
  rw [mem_Icc] at i r t
  unfold pivotDual
  unfold pivotMate at j
  omega

theorem pivot_atom (q : Fintype.card K=81) (p : h<80) (u : d≤16)
    (i : m∈Icc 1 80) (j : n=pivotMate (h+5*d) m)
    (r : a∈Icc 1 16) (t : b∈Icc 1 16) :
    (∑ v : K, v^(80-h)*(v^(m-5*a)*(m.choose (5*a) : K)*
      (v^(n-5*b)*(n.choose (5*b) : K)))) =
      if b=pivotDual d a then -((m.choose (5*a) : K)*(n.choose (5*b) : K)) else 0 := by
  by_cases x : 5*a≤m
  · by_cases y : 5*b≤n
    · have w (v : K) :
          v^(80-h)*(v^(m-5*a)*(m.choose (5*a) : K)*(v^(n-5*b)*(n.choose (5*b) : K))) =
          ((m.choose (5*a) : K)*(n.choose (5*b) : K))*v^(80-h+(m-5*a)+(n-5*b)) := by
        rw [pow_add,pow_add];ring
      simp only [w,← mul_sum]
      rw [pivot_power_sum q (by omega)]
      simp only [pivot_exponent p u i j r t x y]
      split <;> simp
    simp [Nat.choose_eq_zero_of_lt (by omega : n<5*b)]
  simp [Nat.choose_eq_zero_of_lt (by omega : m<5*a)]

theorem pivot_product (q : Fintype.card K=81) (p : h<80) (u : d≤16)
    (i : m∈Icc 1 80) (j : n=pivotMate (h+5*d) m) :
    ∑ v : K, v^(80-h)*(pivotRow m v*pivotRow n v) = -(pivotCoeff m n d : K) := by
  rw [pivot_coefficient,← sum_neg_distrib]
  simp only [pivotRow,Finset.sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a r
  rw [sum_comm]
  rw [sum_congr rfl (fun b t => pivot_atom q p u i j r t),sum_ite_eq',if_pos (pivot_dual _ _)]

end FormalResearch.Discrete.Tight.Packed
