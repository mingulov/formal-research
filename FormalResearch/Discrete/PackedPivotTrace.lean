import FormalResearch.Discrete.PackedPivotCount

/-!
# A trace polynomial selecting one sixteenth root
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x y : K}

/-- The absolute trace at order 81, kept in the ambient field. -/
def pivotTrace (x : K) := (x+x^9)+(x+x^9)^3

theorem pivot_trace_add (a b : K) :
    pivotTrace (a+b)=pivotTrace a+pivotTrace b := by
  unfold pivotTrace
  rw [show (a+b)^9=a^9+b^9 from add_pow_char_pow a b 3 2,add_add_add_comm a b,
    add_pow_char _ _ 3]
  ring

theorem pivot_trace_base [Fintype K] (q : Fintype.card K=81) (x : K) :
    (pivotTrace x)^3=pivotTrace x := by
  have r : (x+x^9)^9=x+x^9 := by
    rw [show (x+x^9)^9=x^9+(x^9)^9 from add_pow_char_pow _ _ 3 2,← pow_mul,
      show 9*9=Fintype.card K from q.symm,FiniteField.pow_card,add_comm]
  rw [pivotTrace,add_pow_char _ _ 3,← pow_mul,show 3*3=9 from rfl,r,add_comm]

theorem pivot_opposite : (-1:K)≠1 := by
  intro h
  have a : (1:K)+1=0 := by rw [← neg_eq_iff_add_eq_zero];exact h
  rw [plane_double] at a
  exact neg_ne_zero.mpr one_ne_zero a

theorem pivot_no_root (t : K) (a : t^9=t) : t^8≠ -1 := by
  intro b
  have w : t≠0 := by intro z;simp [z] at b
  rw [pow_succ,b,neg_one_mul] at a
  have e : t+t=0 := neg_eq_iff_add_eq_zero.mp a
  rw [plane_double] at e
  exact neg_ne_zero.mpr w e

theorem pivot_difference (p : y^8=1) : (y^2-y)^2≠ -1 := by
  intro a
  have d : (y+1)^9=y+1 := by
    rw [show (y+1)^9=y^9+1^9 from add_pow_char_pow _ _ 3 2,pow_succ,p,one_mul,one_pow]
  have h : (y+1)^2=y^2-y+1 := by
    calc
      _ = y^2+(y+y)+1 := by ring
      _ = _ := by rw [plane_double,sub_eq_add_neg]
  have e : ((y^2-y)+1)^2= -(y^2-y) := by
    let v := y^2-y
    calc
      _ = v^2+(v+v)+1 := by unfold v;ring
      _ = _ := by rw [plane_double,show v^2= -1 from a];unfold v;ring
  exact pivot_no_root _ d (by rw [show 8=2*2*2 from rfl,pow_mul,pow_mul,h,e,neg_sq,a])

theorem pivot_trace_select (p : y^16=1) :
    pivotTrace (y-y^2)=0 ↔ y=1 := by
  refine ⟨fun b => ?_,by intro e;simp [e,pivotTrace]⟩
  let v := (y-y^2)+(y-y^2)^9
  have e : v=0 ∨ v^2= -1 := by
    have d : v*(v^2+1)=0 := by
      calc
        _ = v+v^3 := by ring
        _ = 0 := b
    exact (mul_eq_zero.mp d).imp_right eq_neg_of_add_eq_zero_left
  have n : y≠0 := by intro c;simp [c] at p
  have a : v=y-y^2+(y^8*y-(y^8*y)^2) := by
    unfold v
    rw [show (y-y^2)^9=y^9-(y^2)^9 from sub_pow_char_pow (p:=3) y _ 2,
      pow_right_comm y 2,pow_succ y 8]
  rcases sq_eq_one_iff.mp (show (y^8)^2=1 by rw [← pow_mul];exact p) with t|t
  · rw [t,one_mul,plane_double,neg_sub] at a
    rw [a] at e
    have z := e.resolve_right (pivot_difference t)
    exact mul_left_cancel₀ n (by rw [← sq,sub_eq_zero.mp z,mul_one])
  rw [t,neg_one_mul,neg_sq] at a
  have z : v=y^2 := by
    calc
      _ = -(y^2+y^2) := by rw [a];ring
      _ = _ := by rw [plane_double,neg_neg]
  rw [z] at e
  have f := e.resolve_left (pow_ne_zero _ n)
  apply (pivot_opposite (K:=K) ?_).elim
  rw [← t,show 8=2*2*2 from rfl,pow_mul,pow_mul,f]
  norm_num

end FormalResearch.Discrete.Tight.Packed
