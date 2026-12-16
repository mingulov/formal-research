import FormalResearch.Discrete.PackedPivotChoose

/-!
# Every slope class is necessary for the unrestricted obstruction
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]

theorem pivot_classes (β : K ≃ₗ[Trice] Signal 4) (D : Set K) :
    (∀ f : K → Trice, ∃ x : SixReturns K,
      (∑ i, x.val i ^ 5) ∈ D ∧ ∑ i, f (x.val i)=0) ↔ ∀ a : K, a^16=1 → a∈D := by
  constructor
  · intro h a p
    obtain ⟨f,_,r⟩ := pivot_select β a p
    obtain ⟨x,w,g⟩ := h f
    exact (r x).mp g ▸ w
  intro h f
  obtain ⟨x,u,_⟩ := pivot_line (show Fintype.card K=81 from orbit_field_size β)
    (AlgHom.id Trice K) 1 0 one_ne_zero f
  exact ⟨x,h _ ((six_eighty_one β _).mp ⟨x,rfl⟩),u⟩

omit [Fintype K] [Algebra Trice K] [CharP K 3] in
theorem pivot_reflect (f : K → Trice) (b : Grade 2 f) (x : SixReturns K) :
    ∑ i, f (x.val i)=∑ i, f (-x.val i) := by
  let g (z : K) := f z-f (-z)
  have p : Grade 1 g := by
    refine grade_reflect (a:=0) ?_ ?_
    · simp only [g,sub_eq_add_neg]
      exact grade_add b (grade_push (grade_pull b (fun z : K => -z) (by intros;abel))
        (fun z : Trice => -z) (by intros;abel))
    intro z
    simp only [g,zero_sub,neg_neg,pow_one,neg_one_mul,neg_sub]
  have w := six_affine (l:=2) (by decide) x.val x.property.1 p
  unfold g at w
  rw [sum_sub_distrib] at w
  exact sub_eq_zero.mp w

omit [Fintype K] [Algebra Trice K] [CharP K 3] in
def pivotNeg (x : SixReturns K) : SixReturns K :=
  ⟨fun i => -x.val i,by simpa only [neg_one_mul] using six_scale x.property.1 (-1),
    fun _ _ h => x.property.2 (neg_injective h)⟩

omit [Fintype K] [Algebra Trice K] [CharP K 3] in
theorem pivot_negative (x : SixReturns K) :
    ∑ i, (pivotNeg x).val i ^ 5= -(∑ i, x.val i ^ 5) := by
  simp only [pivotNeg,show ∀ t : K, (-t)^5= -(t^5) by intro;ring,sum_neg_distrib]

end FormalResearch.Discrete.Tight.Packed
