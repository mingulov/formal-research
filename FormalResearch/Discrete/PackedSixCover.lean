import FormalResearch.Discrete.PackedSixCenter

/-!
# The two rational branches cover every distinct six-point return
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {i : K}

omit [CharP K 3] in
theorem six_branch {A B C D : K} (a : A ≠ 0) (p : A*B=C*D) (q : C^3=A^2*D) :
    ∃ t, sixFrame i A B C D = fun j => A*sixSeed i t j := by
  have e : ∃ t, C=A*t ∧ D=A*t^3 ∧ B=A*t^4 := by
    let t := C/A
    have c : C=A*t := (mul_div_cancel₀ C a).symm
    have d : D=A*t^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 a)
      rw [← q,c]
      ring
    refine ⟨t,c,d,?_⟩
    apply mul_left_cancel₀ a
    rw [p,c,d]
    ring
  obtain ⟨t,rfl,rfl,rfl⟩ := e
  refine ⟨t,?_⟩
  funext j
  fin_cases j <;> simp [sixSeed,sixFrame] <;> ring

omit [CharP K 3] in
theorem six_exchange (i A B C D : K) :
    sixFrame i A B C D = sixFrame (-i) A B D C := by
  funext j
  fin_cases j <;> simp [sixFrame] <;> ring

theorem six_cover (h : i^2= -1) (x : Fin 6 → K) (m : Moments x)
    (f : Function.Injective x) :
    ∃ v z j t, z ≠ 0 ∧ j^2= -1 ∧ t^9≠t ∧ x=sixChart v z j t := by
  obtain ⟨v,A,B,C,D,e⟩ := six_center h x m
  have r := six_shift m (-v)
  rw [e,six_equations h] at r
  have s : Function.Injective (sixFrame i A B C D) := by
    rw [← e]
    exact fun _ _ u => f (add_right_cancel u)
  have a := six_nonzero r.1 r.2 s
  have w : ∃ j t, j^2= -1 ∧ sixFrame i A B C D = fun u => A*sixSeed j t u := by
    rcases six_branches r.1 r.2 with b|b
    · obtain ⟨t,v⟩ := six_branch (i:=i) a r.1 b
      exact ⟨i,t,h,v⟩
    obtain ⟨t,v⟩ := six_branch (i:=-i) a (r.1.trans (mul_comm C D)) b
    exact ⟨-i,t,by rw [neg_sq,h],(six_exchange _ _ _ _ _).trans v⟩
  obtain ⟨j,t,g,u⟩ := w
  have y : x=sixChart v A j t := by
    funext l
    have o : x l + -v=A*sixSeed j t l := congrFun (e.trans u) l
    rw [sixChart,← o,add_assoc,neg_add_cancel,add_zero]
  rw [y] at f
  exact ⟨v,A,j,t,a,g,((six_distinct g t v A).mp f).2,y⟩

end FormalResearch.Discrete.Tight.Packed
