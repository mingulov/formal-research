import FormalResearch.Discrete.PackedDefectUnique

/-!
# Every cubic aggregate below the quarter threshold is a signed trace selector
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
theorem defect_trace (A : K →+ Trice) (p : ∀ x, algebraMap Trice K (A x)=pivotTrace x)
    (a : DefectSlope K) :
    DefectTargets (pivotSelect A a.val) a := by
  intro x
  let z := ∑ i, x.val i ^ 5
  have e : ∑ i, x.val i ^ 10= -z^2 :=
    tally_twice x.val x.property.1 x.property.2 (l:=2) (by decide) (by decide)
  have d : z^16=1 := (six_eighty_one β z).mp ⟨x,rfl⟩
  have w : (z/a.val)^16=1 := by rw [div_pow,d,a.property,div_one]
  have b : a.val≠0 := by intro m;have y:=a.property;simp [m] at y
  simp only [pivotSelect,← map_sum,sum_add_distrib,← Finset.sum_div,e,neg_div,
    ← div_pow,← sub_eq_add_neg]
  rw [← map_eq_zero_iff (algebraMap Trice K) (algebraMap Trice K).injective,p,
    pivot_trace_select w,div_eq_one_iff_eq b]

include β in
/-- This classifies the vector of aggregates, not the underlying function.
The map A is the absolute trace into Trice (existence: pivot_trace_map). -/
theorem defect_classify (A : K →+ Trice) (h : ∀ x, algebraMap Trice K (A x)=pivotTrace x)
    (p : Grade 3 f) :
    defectTotal f < 720*324 ↔
      ∃ a : DefectSlope K, ∃ c : Trice, (c=1 ∨ c= -1) ∧ ∀ x : SixReturns K,
        ∑ i, f (x.val i)=c * ∑ i, A (x.val i^5/a.val+x.val i^10/a.val^2) := by
  rw [(defect_optimum β).2.2.1 f p]
  constructor
  · rintro ⟨a,m⟩
    exact ⟨a,defect_unique β p (pivot_cubic A _) (a:=a) m (defect_trace β A h a)⟩
  rintro ⟨a,c,d,t⟩
  have e : c≠0 := by rcases d with rfl|rfl <;> simp
  refine ⟨a,?_⟩
  intro x
  rw [t,mul_eq_zero,or_iff_right e]
  exact defect_trace β A h a x

end FormalResearch.Discrete.Tight.Packed
