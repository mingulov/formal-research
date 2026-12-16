import FormalResearch.Discrete.PackedGradeSum

/-!
# A degree deficit forces a nonzero simultaneous zero on a ternary cube
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k m t : ℕ}

theorem grade_warning (d : Fin t → ℕ) (g : Fin t → Signal k → Trice)
    (p : ∀ i, Grade (d i) (g i)) (z : ∀ i, g i 0 = 0) (e : ∑ i, d i < k) :
    ∃ x, x ≠ 0 ∧ ∀ i, g i x = 0 := by
  by_contra! bad
  have h := grade_sum (by omega : 2*∑ i, d i < 2*k) (grade_check univ d g p)
  have a : (fun x => ∏ i, (1-(g i x)^2)) = fun x => if x = 0 then (1:Trice) else 0 := by
    funext x
    rw [grade_indicator]
    by_cases q : x=0
    · simp [q,z]
    obtain ⟨i,hi⟩ := bad x q
    rw [if_neg q,if_neg (fun y => hi (y i (mem_univ _)))]
  change ∑ x, (fun y => ∏ i, (1-(g i y)^2)) x = 0 at h
  rw [a] at h
  simp at h

variable {K : Type} [Field K] {u : K} {f : K → Trice}

def gradeCost (D : ℕ) := 2*((D-2)/2)

theorem grade_plane (p : Grade m f) (u : K) :
    Grade (gradeCost m) (fun v => ∑ i, f (planeNine u v i)) := by
  have e : (fun v => ∑ i, f (planeNine u v i)) =
      fun v => tri u f v + tri u f (-v) + tri u f 0 := by
    funext v
    simp only [planeNine,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,tri,zero_add,zero_sub,
      show v-u = -(u-v) by abel,show -v-u = -(u+v) by abel,
      show v+u = u+v by abel,show -v+u = u-v by abel]
    abel
  rw [e]
  exact grade_pair (tri_grade u p)

theorem grade_plane_zero (u : K) :
    ∑ i, f (planeNine u 0 i) = 0 := by
  simp [planeNine,Fin.sum_univ_succ]
  calc
    _ = 3*(f 0 + f u + f (-u)) := by ring
    _ = 0 := by rw [show (3:Trice)=0 by decide,zero_mul]

end FormalResearch.Discrete.Tight.Packed
