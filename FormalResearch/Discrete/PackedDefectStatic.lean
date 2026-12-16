import FormalResearch.Discrete.PackedDefectColumns

/-!
# A small cubic miss set must be exactly one whole class
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f : K → Trice}

def DefectSingle (f : K → Trice) :=
  ∃ a : DefectSlope K, ∀ x : SixReturns K, (∑ i, f (x.val i)=0 ↔ ∑ i, x.val i^5=a.val)

omit [Algebra Trice K] in
theorem defect_constant (q : Fintype.card K=81) (r : orderOf u=5)
    (h : ∀ a v, defectOrbit u f a v=defectOrbit u f a 0) :
    defectTotal f=720*81*#{a | defectOrbit u f a 0=0} := by
  rw [defect_count q r]
  have e (a) : defectSlice u f a=81*(if defectOrbit u f a 0=0 then (1:ℕ) else 0) := by
    unfold defectSlice
    by_cases w : defectOrbit u f a 0=0
    · have g (v) := (h a v).trans w
      simp [g,q]
    have g (v) : defectOrbit u f a v ≠ 0 := (h a v).symm ▸ w
    simp [g]
  simp only [e,← mul_sum,sum_boole,Nat.cast_id,mul_assoc]

include β in
theorem defect_single (r : orderOf u=5) (p : Grade 3 f) (e : defectTotal f<720*324) :
    DefectSingle f := by
  have q : Fintype.card K=81 := orbit_field_size β
  have h (a) (v) : defectOrbit u f a v=defectOrbit u f a 0 := by
    by_contra d
    exact e.not_ge (defect_move β r p a v d)
  rw [defect_constant q r h] at e
  have t := defect_columns β r p 0
  have j : #{a | defectOrbit u f a 0=0}=1 := by omega
  obtain ⟨a,w⟩ := card_eq_one.mp j
  refine ⟨a,?_⟩
  intro x
  obtain ⟨⟨b,v,σ⟩,rfl⟩ := (defect_chart q r).surjective x
  have l : (∑ i, f ((defectBuild r (b,v,σ)).val i))=defectOrbit u f b v :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  rw [l,h,(defect_read r _).1]
  change defectOrbit u f b 0=0 ↔ b.val=a.val
  have y := Finset.ext_iff.mp w b
  simpa only [mem_filter,mem_univ,true_and,mem_singleton,Subtype.val_inj] using y

end FormalResearch.Discrete.Tight.Packed
