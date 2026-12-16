import FormalResearch.Discrete.PackedDefectKernel

/-!
# Translation differences of a cubic are forced by the squared slope
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f : K → Trice}

include β in
theorem defect_quadratic_map (r : orderOf u=5) (p : Grade 2 f) :
    ∃ B : normFixed K 2 →+ Trice, ∀ a v, defectOrbit u f a v=B (defectRoot a) := by
  let L (z : K) (_ : Fin 1) := f z
  obtain ⟨D,t⟩ := norm_factor (s:=2) (l:=2) β (by decide) (by decide) L (fun _ => p)
  let B : normFixed K 2 →+ Trice :=
    ⟨⟨fun y => D y 0,by simp⟩,by intros;simp⟩
  refine ⟨B,?_⟩
  intro a v
  let x := defectPoint u a v
  have h : Moments x := six_shift (six_scale (orbit_moments (l:=2) r (by decide) (z:=1)) _) _
  have s : (∑ i, normSymbol (s:=2) β (x i))=defectRoot a := by
    apply Subtype.ext
    refine (norm_total (s:=2) (orbit_field_size β) x).trans ?_
    have c := tally_twice x h (defect_injective r a v) (l:=2) (by decide) (by decide)
    change ∑ i, x i ^ 10= -(a.val^2)
    exact c.trans (congrArg (fun t : K => -(t^2)) (defect_moments r a v).1)
  have z := congrFun (t x h) 0
  rw [Finset.sum_apply,s] at z
  exact z

include β in
theorem defect_shift (r : orderOf u=5) (p : Grade 3 f) (w : K) :
    ∃ B : normFixed K 2 →+ Trice, ∀ a v,
      defectOrbit u f a (v+w)=defectOrbit u f a v+B (defectRoot a) := by
  obtain ⟨B,t⟩ := defect_quadratic_map β r (f:=slide w f) (p w)
  refine ⟨B,?_⟩
  intro a v
  rw [← t a v]
  simp only [defectOrbit,defectPoint,slide,sum_sub_distrib,← add_assoc]
  abel

end FormalResearch.Discrete.Tight.Packed
