import FormalResearch.Discrete.PackedOrbitWindow
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The vanishing polynomial has constant derivative
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial

variable {K ι : Type} [Field K] [Fintype ι] (x : ι → K)

def rootBook : K[X] := ∏ i, (X-C (x i))

theorem rootBook_degree : (rootBook x).natDegree=Fintype.card ι := by
  rw [rootBook,natDegree_finsetProd_X_sub_C_eq_card,card_univ]

theorem rootBook_lead : (rootBook x).coeff (Fintype.card ι)=1 := by
  rw [← rootBook_degree x]
  exact (monic_prod_X_sub_C x univ).coeff_natDegree

theorem rootBook_eval (i : ι) : eval (x i) (rootBook x)=0 := by
  rw [rootBook,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem rootBook_slope (i : ι) : eval (x i) (derivative (rootBook x))=slopeAt x i := by
  rw [rootBook,derivative_prod_finset,eval_finsetSum,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,eval_prod,
      eval_sub,eval_X,eval_C,slopeAt]
  intro j _ b
  simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,eval_prod,
    eval_sub,eval_X,eval_C]
  exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm b,mem_univ _⟩) (sub_self _)

theorem rootBook_derivative (h : Moments x) (f : Function.Injective x)
    (p : 0 < Fintype.card ι) :
    derivative (rootBook x)=C (∑ i, x i^(Fintype.card ι-1)) := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ f
  · intro i
    rw [rootBook_slope,odd_slope x h,eval_C]
  have d := natDegree_derivative_le (rootBook x)
  rw [rootBook_degree] at d
  rw [natDegree_C]
  omega

theorem rootBook_linear (h : Moments x) (f : Function.Injective x)
    (p : 0 < Fintype.card ι) :
    (rootBook x).coeff 1=∑ i, x i^(Fintype.card ι-1) := by
  have a := coeff_derivative (rootBook x) 0
  rw [rootBook_derivative x h f p] at a
  simpa only [coeff_C_zero,Nat.cast_zero,zero_add,mul_one] using a.symm

theorem rootBook_sparse [CharP K 3] (h : Moments x) (f : Function.Injective x)
    (p : 0 < Fintype.card ι) {j : ℕ} (u : j ≠ 1) (v : j % 3 ≠ 0) :
    (rootBook x).coeff j=0 := by
  have b : (j:K)≠0 := by rw [Ne,CharP.cast_eq_zero_iff K 3];omega
  have t := coeff_derivative (rootBook x) (j-1)
  rw [rootBook_derivative x h f p,coeff_C,if_neg (by omega),
    ← Nat.cast_succ,Nat.succ_eq_add_one,show j-1+1=j by omega] at t
  exact (mul_eq_zero.mp t.symm).resolve_right b

end FormalResearch.Discrete.Tight.Packed
