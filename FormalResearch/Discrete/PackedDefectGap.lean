import FormalResearch.Discrete.PackedDefectQuadratic

/-!
# Optimal scalar error and the gap above the optimum
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  (β : K ≃ₗ[Trice] Signal 4) {f : K → Trice}

include β in
theorem defect_gap (p : Grade 3 f) :
    (defectTotal f=720*81 ∧ DefectSingle f) ∨ 720*324≤defectTotal f := by
  have q : Fintype.card K=81 := orbit_field_size β
  obtain ⟨u,r⟩ := orbit_root (K:=K) (b:=5) (by rw [q];decide)
  rcases lt_or_ge (defectTotal f) (720*324) with e|e
  · have s := defect_single β r p e
    refine Or.inl ⟨?_,s⟩
    obtain ⟨a,h⟩ := s
    exact defect_exact q r f a h
  exact Or.inr e

include β in
theorem defect_selectors (a : DefectSlope K) :
    ∃ f : K → Trice, Grade 3 f ∧ ¬Grade 2 f ∧ defectTotal f=720*81 ∧
      ∀ x : SixReturns K, ∑ i, f (x.val i)=0 ↔ ∑ i, x.val i^5=a.val := by
  have q : Fintype.card K=81 := orbit_field_size β
  obtain ⟨u,r⟩ := orbit_root (K:=K) (b:=5) (by rw [q];decide)
  obtain ⟨g,p,h,e⟩ := pivot_select_exact β _ a.property
  exact ⟨g,p,h,defect_exact q r g a e,e⟩

include β in
/-- A cubic check buys an exact factor four in the minimum error.
All counts here concern ordered distinct inputs. -/
theorem defect_optimum :
    (∃ f : K → Trice, Grade 3 f ∧ defectTotal f=720*81) ∧
    (∀ f : K → Trice, Grade 3 f → 720*81 ≤ defectTotal f) ∧
    (∀ f : K → Trice, Grade 3 f → (defectTotal f<720*324 ↔ DefectSingle f)) ∧
    (∃ f : K → Trice, Grade 2 f ∧ defectTotal f=720*324) ∧
    ∀ f : K → Trice, Grade 2 f → (defectTotal f=720*324 ∨ defectTotal f=720*1296) := by
  obtain ⟨g,p,_,h,_⟩ := defect_selectors β ⟨1,one_pow _⟩
  refine ⟨⟨g,p,h⟩,?_,?_,defect_quadratic_attain β,fun _ => defect_quadratic β⟩
  · intro f v
    have := defect_gap β v
    omega
  intro f v
  have q : Fintype.card K=81 := orbit_field_size β
  obtain ⟨u,r⟩ := orbit_root (K:=K) (b:=5) (by rw [q];decide)
  refine ⟨defect_single β r v,?_⟩
  rintro ⟨a,e⟩
  rw [defect_exact q r f a e]
  decide

end FormalResearch.Discrete.Tight.Packed
