import FormalResearch.Discrete.PackedLee
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Eliminating power moments without a polynomial discriminant

Subtract two products with one omitted index each. The highest
term cancels, so their sums are equal under the moment tests. This
argument permits repetitions and works over an arbitrary field.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


variable {K ι : Type} [Field K] [Fintype ι] (x : ι → K)

/-- Every ordinary power sum through degree |ι|−2 vanishes. -/
def Moments (x : ι → K) := ∀ j : ℕ, j+2 ≤ Fintype.card ι → ∑ i, x i ^ j = 0

theorem product_test (h : Moments x) {α : Type} (w : α → K) (S : Finset α)
    (j : ℕ) (hj : j+S.card+2 ≤ Fintype.card ι) :
    ∑ i, x i^j * ∏ a ∈ S, (x i - w a) = 0 := by
  induction S using Finset.induction_on generalizing j with
  | empty => simpa using h j (by simpa using hj)
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at hj
    have H := ih (j+1) (by omega)
    have G := ih j (by omega)
    simp_rw [prod_insert ha]
    have R := sub_eq_zero.mpr (H.trans ((congrArg (w a * ·) G).trans (mul_zero _)).symm)
    rw [mul_sum,← sum_sub_distrib] at R
    refine Eq.trans ?_ R
    apply sum_congr rfl
    intro i _
    ring

def slopeAt (x : ι → K) (i : ι) := ∏ j ∈ univ.erase i, (x i - x j)

theorem slope_sum (i : ι) : ∑ a, ∏ j ∈ univ.erase i, (x a - x j) = slopeAt x i :=
  sum_eq_single_of_mem i (mem_univ i) fun _ _ hb =>
    prod_eq_zero (mem_erase.mpr ⟨hb,mem_univ _⟩) (sub_self _)

theorem slope_equal (h : Moments x) (i j : ι) : slopeAt x i = slopeAt x j := by
  by_cases e : i = j
  · rw [e]
  let S := (univ.erase i).erase j
  have a : j ∈ (univ.erase i : Finset ι) := mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩
  have b : i ∈ (univ.erase j : Finset ι) := mem_erase.mpr ⟨e,mem_univ _⟩
  have c := calc
    0 < (univ.erase i).card := card_pos.mpr ⟨j,a⟩
    _ = Fintype.card ι - 1 := by rw [card_erase_of_mem (mem_univ _),card_univ]
  have z := product_test x h x S 0 (by unfold S; rw [card_erase_of_mem a,
    card_erase_of_mem (mem_univ _),card_univ]; omega)
  simp only [pow_zero,one_mul] at z
  rw [← slope_sum,← slope_sum,← sub_eq_zero,← sum_sub_distrib,← mul_zero (x i - x j),← z,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [← prod_erase_mul _ _ a,← prod_erase_mul _ _ b,erase_right_comm (a:=j) (b:=i)]
  unfold S
  ring

end FormalResearch.Discrete.Tight.Packed
