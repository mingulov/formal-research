import FormalResearch.Discrete.PackedPivotComplete

/-!
# At optimal unrestricted width the quadratic classification no longer holds
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4)

include β in
theorem pivot_select_exact (a : K) (u : a^16=1) :
    ∃ f : K → Trice, Grade 3 f ∧ ¬Grade 2 f ∧ ∀ x : SixReturns K,
      (∑ i, f (x.val i)=0 ↔ ∑ i, x.val i ^ 5=a) := by
  obtain ⟨f,p,r⟩ := pivot_select β a u
  refine ⟨f,p,?_,r⟩
  intro d
  obtain ⟨x,h⟩ := (six_eighty_one β a).mpr u
  have q : ∑ i, f ((pivotNeg x).val i)=0 := (pivot_reflect _ d x).symm.trans ((r x).mpr h)
  have w := (r (pivotNeg x)).mp q
  rw [pivot_negative,h] at w
  have c : a+a=0 := neg_eq_iff_add_eq_zero.mp w
  rw [plane_double,neg_eq_zero] at c
  simp [c] at u

include β in
theorem pivot_pair (a : Fin 2 → K) (u : ∀ i, a i ^ 16=1) (w : a 0≠a 1) :
    ∃ f : K → Signal 2, SideSafe β 2 f ∧
      (∀ j, Grade 3 (fun x => f x j) ∧ ¬Grade 2 (fun x => f x j)) ∧
      ∃ x : SixReturns K,
        (∀ g : K → Trice, Grade 2 g → ∑ i, g (x.val i)=∑ i, g (-x.val i)) ∧
        ∑ i, f (x.val i) ≠ ∑ i, f (-x.val i) := by
  choose g p q r using fun i => pivot_select_exact β _ (u i)
  let f (x : K) (j : Fin 2) := g j x
  refine ⟨f,?_,fun j => ⟨p j,q j⟩,?_⟩
  · rw [norm_safe_iff (s:=2)]
    intro x h t b
    let z : SixReturns K := ⟨x,h,t⟩
    have s (j : Fin 2) : ∑ i, z.val i ^ 5=a j := by
      apply (r j z).mp
      simpa only [f,Finset.sum_apply,Pi.zero_apply,z] using congrFun b j
    exact w ((s 0).symm.trans (s 1))
  obtain ⟨x,h⟩ := (six_eighty_one β _).mpr (u 0)
  refine ⟨x,fun g d => pivot_reflect _ d x,?_⟩
  intro b
  have t : ∑ i, g 0 (x.val i)=∑ i, g 0 ((pivotNeg x).val i) := by
    simpa only [f,Finset.sum_apply,pivotNeg] using congrFun b 0
  have m := (r 0 (pivotNeg x)).mp (t.symm.trans ((r 0 x).mpr h))
  rw [pivot_negative,h] at m
  have c : a 0+a 0=0 := neg_eq_iff_add_eq_zero.mp m
  rw [plane_double,neg_eq_zero] at c
  have z := u 0
  simp [c] at z

end FormalResearch.Discrete.Tight.Packed
