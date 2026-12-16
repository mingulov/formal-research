import FormalResearch.Discrete.PackedStripMass

/-!
# Bounding the collision count by the size of the radical
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] (f : V → Trice)

theorem strip_reindex : stripPairs f =
    ∑ y, ∑ z, stripWeight (f (z+y)) (f z) := by
  unfold stripPairs
  rw [sum_comm,sum_comm (f:=fun y z => stripWeight (f (z+y)) (f z))]
  exact sum_congr rfl fun z _ =>
    (Equiv.sum_comp (Equiv.addLeft z) (fun x => stripWeight (f x) (f z))).symm

theorem strip_line (p : Grade 2 f) (h : f 0=0) (y : V) :
    3*(∑ z, stripWeight (f (z+y)) (f z)) ≤
      Fintype.card V+2*Fintype.card V*(if y∈stripRadical f then 1 else 0) := by
  by_cases r : y∈stripRadical f
  · rw [if_pos r]
    have e : (∑ z, stripWeight (f (z+y)) (f z)) ≤ Fintype.card V := by
      refine (sum_le_sum (g:=fun _ => 1) (fun z _ => ?_)).trans_eq ?_
      · unfold stripWeight;split <;> omega
      simp
    omega
  rw [if_neg r,mul_zero,add_zero]
  have t : ∃ w, f (y+w)≠f y+f w := by simpa [stripRadical] using r
  obtain ⟨w,d⟩ := t
  let H (z) := f (z+y)-f z
  have e : H w-H 0≠0 := by
    simp only [H,zero_add,h,sub_zero,sub_ne_zero]
    rw [add_comm w y]
    exact fun b => d (sub_eq_iff_eq_add.mp b)
  have l (z) : H (z+w)=H z+(H w-H 0) := by
    have b : H (z+w)-H z=H (0+w)-H 0 := p y w z 0
    rw [zero_add,sub_eq_iff_eq_add,add_comm (H w-H 0)] at b
    exact b
  have b := defect_affine_count H w e l
  simpa only [stripWeight,H,sub_eq_zero] using b.le

theorem strip_pair_bound (p : Grade 2 f) (h : f 0=0) :
    3*stripPairs f ≤ (Fintype.card V)^2+
      2*Fintype.card V*(stripRadical f).card := by
  rw [strip_reindex,mul_sum]
  refine (sum_le_sum (fun y _ => strip_line f p h y)).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,sq]

end FormalResearch.Discrete.Tight.Packed
