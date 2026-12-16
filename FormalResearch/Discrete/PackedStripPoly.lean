import FormalResearch.Discrete.PackedStripBand

/-!
# How the forbidden band controls the zero set
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {k s : ℕ}
  {c : Fin k → K}

theorem strip_roots (q : Fintype.card K=3^k)
    (h : ∀ j, c j≠0 → s≤j.val ∧ j.val+s≤k) (d : ∃ z, polyAdd c z≠0) :
    (3^s)^2 * #{z : K | polyAdd c z=0} ≤ Fintype.card K := by
  let S := univ.filter (fun j => c j≠0)
  let P : K[X] := ∑ j ∈ S, C (c j)*X^(3^(j.val-s))
  have e (z : K) : P.eval (z^(3^s))=polyAdd c z := by
    unfold P
    rw [eval_finsetSum]
    calc
      _ = ∑ j ∈ S, c j * z^(3^j.val) := by
        apply sum_congr rfl
        intro j hj
        have t := (h j (mem_filter.mp hj).2).1
        rw [eval_mul,eval_C,eval_pow,eval_X,← pow_mul,← pow_add 3,Nat.add_sub_of_le t]
      _ = _ := by
        apply sum_subset (subset_univ S)
        intro j _ a
        have b : c j=0 := by by_contra p;exact a (mem_filter.mpr ⟨mem_univ _,p⟩)
        rw [b,zero_mul]
  obtain ⟨z,u⟩ := d
  have t : P ≠ 0 := by
    intro a
    apply u
    rw [← e,a,eval_zero]
  have l : P.natDegree ≤ 3^(k-2*s) := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have v := h j (mem_filter.mp hj).2
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have w : 2*s≤k := by
    by_contra! g
    have a : S=∅ := eq_empty_iff_forall_notMem.mpr (fun j hj => by
      have := h j (mem_filter.mp hj).2;omega)
    exact t (by simp [P,a])
  let Z := univ.filter (fun y : K => polyAdd c y=0)
  have b : Function.Injective (fun y : K => y^(3^s)) := iterateFrobenius_inj K 3 s
  have g : Z.card ≤ P.natDegree := by
    rw [← card_image_of_injective Z b]
    apply card_le_degree_of_subset_roots
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [mem_roots t,IsRoot,e]
    exact (mem_filter.mp hx).2
  refine (Nat.mul_le_mul_left _ (g.trans l)).trans_eq ?_
  rw [q,← pow_mul,mul_comm s 2,← pow_add,Nat.add_sub_of_le w]

end FormalResearch.Discrete.Tight.Packed
