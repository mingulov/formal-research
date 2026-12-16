import FormalResearch.Discrete.PackedTwicePolynomial

/-!
# A parity-free second reading of the missing slope
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial

variable {K ι : Type} [Field K] [Fintype ι] (x : ι → K) {n l : ℕ}

def tally (u : ℕ) := ∑ i, x i^u

theorem tally_recur (j : ℕ) (e : Fintype.card ι=n) :
    tally x (n+j)+(∑ k ∈ range n, (rootBook x).coeff k*tally x (k+j))=0 := by
  have g : ∀ i, x i^(n+j)+(∑ k ∈ range n, (rootBook x).coeff k*x i^(k+j))=0 := by
    intro i
    have a := rootBook_eval x i
    rw [eval_eq_sum_range,rootBook_degree,e,sum_range_succ,← e,rootBook_lead,e,one_mul] at a
    have t := congrArg (· * x i^j) a
    rw [add_mul,sum_mul,zero_mul] at t
    simp only [mul_assoc,← pow_add] at t
    rwa [add_comm] at t
  unfold tally
  simp only [mul_sum]
  rw [sum_comm,← sum_add_distrib]
  exact sum_eq_zero fun i _ => g i

theorem tally_one [CharP K 3] (h : Moments x) (f : Function.Injective x)
    (e : Fintype.card ι=3*l) (a : 1 ≤ l) (j : ℕ)
    (u : j % 3=1) (v : j < 2*(3*l-1)) : tally x j=0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases w : j+2 ≤ Fintype.card ι
    · exact h j w
    have r := tally_recur x (j-3*l) e
    rw [show 3*l+(j-3*l)=j by omega] at r
    have z : (∑ k ∈ range (3*l), (rootBook x).coeff k*tally x (k+(j-3*l)))=0 := by
      apply sum_eq_zero
      intro k hk
      rw [mem_range] at hk
      by_cases b : k=1
      · rw [show tally x (k+(j-3*l))=0 from h _ (by omega),mul_zero]
      by_cases c : k%3=0
      · rw [ih _ (by omega) (by omega) (by omega),mul_zero]
      rw [rootBook_sparse x h f (by omega) b c,zero_mul]
    rwa [z,add_zero] at r

/-- The double-index moment equals minus the square, with no parity
restriction on the number of distinct entries. -/
theorem tally_twice [CharP K 3] (h : Moments x) (f : Function.Injective x)
    (e : Fintype.card ι=3*l) (a : 1 ≤ l) :
    (∑ i, x i^(2*(3*l-1))) = -(∑ i, x i^(3*l-1))^2 := by
  have r := tally_recur x (3*l-2) e
  rw [show 3*l+(3*l-2)=2*(3*l-1) by omega,
    sum_eq_single_of_mem 1 (mem_range.mpr (by omega))] at r
  · rw [rootBook_linear x h f (by omega),e,show 1+(3*l-2)=3*l-1 by omega] at r
    unfold tally at r
    rw [sq]
    exact eq_neg_of_add_eq_zero_left r
  intro k hk b
  rw [mem_range] at hk
  by_cases c : k%3=0
  · rw [tally_one x h f e a _ (by omega) (by omega),mul_zero]
  rw [rootBook_sparse x h f (by omega) b c,zero_mul]

end FormalResearch.Discrete.Tight.Packed
