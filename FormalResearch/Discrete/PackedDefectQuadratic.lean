import FormalResearch.Discrete.PackedDefectDouble

/-!
# A quadratic check misses precisely a quarter or all of the sets
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4) {u : Kˣ} {f : K → Trice}

include β in
theorem defect_quadratic (p : Grade 2 f) :
    defectTotal f=720*324 ∨ defectTotal f=720*1296 := by
  have q : Fintype.card K=81 := orbit_field_size β
  obtain ⟨u,r⟩ := orbit_root (K:=K) (b:=5) (by rw [q];decide)
  obtain ⟨B,t⟩ := defect_quadratic_map β r p
  rw [defect_constant q r (fun a v => (t a v).trans (t a 0).symm)]
  by_cases e : ∃ a, B (defectRoot a) ≠ 0
  · left
    simp only [t,defect_kernel_exact q B e]
  right
  push Not at e
  simp [t,e,defect_slope_count q]

include β in
theorem defect_quadratic_attain :
    ∃ f : K → Trice, Grade 2 f ∧ defectTotal f=720*324 := by
  have q : Fintype.card K=81 := orbit_field_size β
  obtain ⟨u,r⟩ := orbit_root (K:=K) (b:=5) (by rw [q];decide)
  let a : DefectSlope K := ⟨1,one_pow _⟩
  obtain ⟨⟨σ,h,d⟩,_⟩ := six_quadratic_width (s:=2) β (by decide)
  have e : ∃ j, defectOrbit u (fun x => σ (x^10) j) a 0 ≠ 0 := by
    by_contra! m
    let z := defectPoint u a 0
    have b : Moments z := six_shift (six_scale (orbit_moments (l:=2) r (by decide) (z:=1)) _) _
    exact side_shield β _ h (by decide) z (defect_injective r a 0) b (fun _ => rfl) m
  obtain ⟨j,c⟩ := e
  obtain ⟨B,g⟩ := defect_quadratic_map β r (d j)
  have e : ∃ v, B (defectRoot v) ≠ 0 := ⟨a,by rw [← g a 0];exact c⟩
  refine ⟨_,d j,?_⟩
  rw [defect_constant q r (fun a v => (g a v).trans (g a 0).symm)]
  simp only [g,defect_kernel_exact q B e]

end FormalResearch.Discrete.Tight.Packed
