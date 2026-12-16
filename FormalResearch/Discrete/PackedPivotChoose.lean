import FormalResearch.Discrete.PackedPivotTrace

/-!
# A cubic scalar check missing exactly one prescribed slope class
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]

theorem pivot_trace_map (β : K ≃ₗ[Trice] Signal 4) :
    ∃ A : K →+ Trice, ∀ x, algebraMap Trice K (A x)=pivotTrace x := by
  obtain ⟨D,w⟩ := norm_prime_section (s:=2) β
  let T : K →+ K := ⟨⟨pivotTrace,by simp [pivotTrace]⟩,pivot_trace_add⟩
  refine ⟨D.comp T,?_⟩
  intro x
  let t := pivotTrace x
  have a : t*(t^2-1)=0 := by
    calc
      _ = t^3-t := by ring
      _ = 0 := sub_eq_zero.mpr (pivot_trace_base (orbit_field_size β) x)
  have r : ∃ v, algebraMap Trice K v=t := by
    rw [mul_eq_zero,sub_eq_zero,sq_eq_one_iff] at a
    rcases a with h|h|h
    · exact ⟨0,by rw [map_zero,h]⟩
    · exact ⟨1,by rw [map_one,h]⟩
    exact ⟨-1,by rw [map_neg,map_one,h]⟩
  obtain ⟨v,h⟩ := r
  change algebraMap Trice K (D t)=t
  rw [← h,w]

def pivotSelect (A : K →+ Trice) (a x : K) := A (x^5/a+x^10/a^2)

omit [Fintype K] [Algebra Trice K] in
theorem pivot_cubic (A : K →+ Trice) (a : K) : Grade 3 (pivotSelect A a) := by
  have x : Grade 1 (fun y : K => y) := grade_linear (by intros;rfl)
  have r : Grade 1 (fun y : K => y^3) := grade_linear (fun y z => add_pow_char y z 3)
  have s : Grade 1 (fun y : K => y^9) := grade_linear (fun y z => add_pow_char_pow y z 3 2)
  have b : Grade 3 (fun y : K => y^5) := by
    rw [show (fun y : K => y^5)=fun y => y^3*y*y by funext;ring]
    exact grade_mul (grade_mul r x) x
  have d : Grade 2 (fun y : K => y^10) := by
    rw [show (fun y : K => y^10)=fun y => y^9*y by funext;ring]
    exact grade_mul s x
  exact grade_push (grade_add (grade_push b (· / a) (fun _ _ => sub_div _ _ _))
    (grade_mono (grade_push d (· / a^2) (fun _ _ => sub_div _ _ _)) (by decide)))
    A (map_sub A)

theorem pivot_select (β : K ≃ₗ[Trice] Signal 4) (a : K) (u : a^16=1) :
    ∃ f : K → Trice, Grade 3 f ∧ ∀ x : SixReturns K,
      (∑ i, f (x.val i)=0 ↔ ∑ i, x.val i ^ 5=a) := by
  obtain ⟨A,p⟩ := pivot_trace_map β
  have r : a≠0 := by intro g;simp [g] at u
  refine ⟨pivotSelect A a,pivot_cubic A a,?_⟩
  intro x
  let y := ∑ i, x.val i ^ 5
  have d : ∑ i, x.val i ^ 10= -y^2 :=
    tally_twice x.val x.property.1 x.property.2 (l:=2) (by decide) (by decide)
  have b : y^16=1 := (six_eighty_one β y).mp ⟨x,rfl⟩
  have w : (y/a)^16=1 := by rw [div_pow,u,b,div_one]
  simp only [pivotSelect,← map_sum,sum_add_distrib,← Finset.sum_div,d,neg_div,
    ← div_pow,← sub_eq_add_neg]
  rw [← map_eq_zero_iff (algebraMap Trice K) (algebraMap Trice K).injective,p,
    pivot_trace_select w,div_eq_one_iff_eq r]

end FormalResearch.Discrete.Tight.Packed
