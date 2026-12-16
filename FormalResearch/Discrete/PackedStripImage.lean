import FormalResearch.Discrete.PackedStripVector

/-!
# A quadratic packet fills its entire linear span up to the gap
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype K] [Fintype ι] [Algebra Trice K]
  {k s l t : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_image (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) (d : t≤s) {f : K → Signal t}
    (p : ∀ j, Grade 2 (fun z => f z j)) (a : Signal t) :
    (∃ z, stripSamples x f z=a) ↔
      ∀ c, (∀ z, stripRead c (stripSamples x f z)=0) → stripRead c a=0 := by
  constructor
  · rintro ⟨z,rfl⟩ c w
    exact w z
  intro e
  have b := strip_lower_at β v m h p a e
  rw [strip_mass] at b
  by_contra! g
  have y : #{z | stripSamples x f z=a}=0 := by simp [g]
  rw [y,mul_zero,zero_add] at b
  have L := Nat.le_of_mul_le_mul_right b (Fintype.card_pos (α:=K))
  have u := Nat.pow_le_pow_right (by decide : 0<3) d
  omega

include β in
theorem strip_subspace (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) (d : t≤s) {f : K → Signal t}
    (p : ∀ j, Grade 2 (fun z => f z j)) :
    ∃ U : AddSubgroup (Signal t), (U : Set (Signal t))=Set.range (stripSamples x f) := by
  refine ⟨{carrier:=Set.range (stripSamples x f),add_mem':=?_,zero_mem':=?_,neg_mem':=?_},rfl⟩
  · rintro _ _ ⟨y,rfl⟩ ⟨z,rfl⟩
    refine (strip_image β v m h d p _).mpr ?_
    intro c w
    rw [map_add,w,w,zero_add]
  · exact (strip_image β v m h d p _).mpr fun c _ => map_zero _
  rintro _ ⟨y,rfl⟩
  refine (strip_image β v m h d p _).mpr ?_
  intro c w
  rw [map_neg,w,neg_zero]

include β in
theorem strip_scale (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) {f : K → Signal t} (p : ∀ j, Grade 2 (fun z => f z j)) :
    (3^s+1)*3^k ≤ 3^t*(3^s*#{z : K | ∑ i, f (z*x i)=0}+3^k) := by
  have a := strip_lower_at β v m h p 0 (fun _ _ => map_zero _)
  rw [strip_mass,orbit_field_size β] at a
  exact a

end FormalResearch.Discrete.Tight.Packed
