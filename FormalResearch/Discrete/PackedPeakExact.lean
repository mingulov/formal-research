import FormalResearch.Discrete.PackedPeakPackage

/-!
# An exact collision identity for even quadratic forms
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] (f : V → Trice)

theorem peak_line (p : Grade 2 f) (h : f 0=0) (e : ∀ x, f (-x)=f x) (y : V) :
    3*(∑ z, stripWeight (f (z+y)) (f z)) =
      Fintype.card V+2*Fintype.card V*(if y∈stripRadical f then 1 else 0) := by
  by_cases r : y∈stripRadical f
  · have a := (mem_filter.mp r).2
    have v : f y=0 := by
      have t := a (-y)
      rw [add_neg_cancel,h,e,plane_double] at t
      exact neg_eq_zero.mp t.symm
    rw [if_pos r]
    have d (z : V) : f (z+y)=f z := by rw [add_comm,a,v,zero_add]
    simp [stripWeight,d]
    omega
  rw [if_neg r,mul_zero,add_zero]
  have t : ∃ w, f (y+w)≠f y+f w := by simpa [stripRadical] using r
  obtain ⟨w,d⟩ := t
  let H (z) := f (z+y)-f z
  have u : H w-H 0≠0 := by
    simp only [H,zero_add,h,sub_zero,sub_ne_zero]
    rw [add_comm w y]
    exact fun b => d (sub_eq_iff_eq_add.mp b)
  have l (z) : H (z+w)=H z+(H w-H 0) := by
    have b : H (z+w)-H z=H (0+w)-H 0 := p y w z 0
    rw [zero_add,sub_eq_iff_eq_add,add_comm (H w-H 0)] at b
    exact b
  simpa only [stripWeight,H,sub_eq_zero] using defect_affine_count H w u l

theorem peak_collision (p : Grade 2 f) (h : f 0=0) (e : ∀ x, f (-x)=f x) :
    3*stripPairs f = (Fintype.card V)^2+2*Fintype.card V*(stripRadical f).card := by
  rw [strip_reindex,mul_sum,sum_congr rfl (fun y _ => peak_line f p h e y)]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
    ← mul_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter,sq]

theorem peak_even (h : f 0=0) (e : ∀ x, f (-x)=f x) (w : ∀ x : V, x= -x → x=0)
    {b : Trice} (n : b≠0) : ∃ u : ℕ, stripMass f b=2*u := by
  let E := Fintype.equivFin V
  let g (x : V) := if E x<E (-x) then stripWeight (f x) b else 0
  have d (x : V) : stripWeight (f x) b=g x+g (-x) := by
    unfold g
    rw [neg_neg,e]
    rcases lt_trichotomy (E x) (E (-x)) with a|a|a
    · rw [if_pos a,if_neg a.not_gt,add_zero]
    · have t : x=0 := w x (E.injective a)
      simp [t,stripWeight,h,n.symm]
    rw [if_neg a.not_gt,if_pos a,zero_add]
  refine ⟨∑ x, g x,?_⟩
  have j : (∑ x : V, g (-x))=∑ x, g x := Equiv.sum_comp (Equiv.neg V) g
  rw [stripMass,sum_congr rfl (fun x _ => d x),sum_add_distrib,j,two_mul]

end FormalResearch.Discrete.Tight.Packed
