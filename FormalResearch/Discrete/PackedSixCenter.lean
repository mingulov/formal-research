import FormalResearch.Discrete.PackedSixSeed

/-!
# Centering a prefix return at the midpoint of its final pair
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {i : K}

theorem six_frame_of_centered (h : i^2= -1) (y : Fin 6 → K) (m : Moments y)
    (u : y 4 + y 5=0) : ∃ A B C D, y=sixFrame i A B C D := by
  let c := y 2-(y 0+y 1)
  let w := y 4
  let C := -c+i*w
  let D := -c-i*w
  have q : C+D=c := by
    calc
      _ = -(c+c) := by unfold C D;ring
      _ = c := by rw [plane_double,neg_neg]
  have r : i*(C-D)=w := by
    calc
      _ = i^2*(w+w) := by unfold C D;ring
      _ = w := by rw [h,plane_double,neg_one_mul,neg_neg]
  have e : y 0 + y 1 + y 2 + y 3=0 := by
    have a := m 1 (by decide)
    simpa [Fin.sum_univ_succ,add_assoc,u] using a
  refine ⟨y 0,y 1,C,D,?_⟩
  funext a
  fin_cases a <;> simp [sixFrame,q,r]
  · unfold c;ring
  · unfold c
    calc
      _ = -(y 0+y 1+y 2) := eq_neg_of_add_eq_zero_right e
      _ = _ := by rw [neg_add_rev (y 0+y 1),← plane_double (y 0+y 1)];ring
  · rfl
  · exact eq_neg_of_add_eq_zero_right u

theorem six_center (h : i^2= -1) (x : Fin 6 → K) (m : Moments x) :
    ∃ v A B C D, (fun a => x a + -v)=sixFrame i A B C D := by
  let v := -(x 4+x 5)
  have e : x 4 + -v + (x 5 + -v) = 0 := by
    calc
      _ = 3*(x 4+x 5) := by unfold v;ring
      _ = 0 := by rw [show (3:K)=0 by simpa using CharP.cast_eq_zero K 3,zero_mul]
  exact ⟨v,six_frame_of_centered h _ (six_shift m (-v)) e⟩

omit [CharP K 3] in
theorem six_nonzero {i A B C D : K} (p : A*B=C*D) (q : C^4+D^4=A^3*B+A*B^3)
    (s : Function.Injective (sixFrame i A B C D)) : A ≠ 0 := by
  intro h
  rw [h,zero_mul] at p
  have v : C=0 ∧ D=0 := by
    rcases mul_eq_zero.mp p.symm with r|r
    · simp [h,r] at q
      exact ⟨r,q⟩
    simp [h,r] at q
    exact ⟨q,r⟩
  exact (by decide : (4:Fin 6) ≠ 5) (s (by simp [sixFrame,v.1,v.2]))

omit [CharP K 3] in
theorem six_branches {A B C D : K} (p : A*B=C*D) (q : C^4+D^4=A^3*B+A*B^3) :
    C^3 = A^2*D ∨ D^3 = A^2*C := by
  have u : (C^3-A^2*D)*(D^3-A^2*C) = 0 := by
    calc
      _ = (C*D)^3-A^2*(C^4+D^4)+A^4*(C*D) := by ring
      _ = 0 := by rw [← p,q];ring
  exact (mul_eq_zero.mp u).imp sub_eq_zero.mp sub_eq_zero.mp

end FormalResearch.Discrete.Tight.Packed
