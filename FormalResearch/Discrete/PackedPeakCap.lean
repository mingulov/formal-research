import FormalResearch.Discrete.PackedPeakGap

/-!
# A projective cap among the coefficient pairs
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x y A B C D : K}

theorem peak_ratio (v : y^27=y) (a : x^28=y^10) (b : (1+x)^28=(1+y)^10) :
    x=y ∧ y^3=y := by
  rw [pow_succ (1+x) 27,pow_succ (1+y) 9,
    show (1+x)^27=1^27+x^27 from add_pow_char_pow _ _ 3 3,
    show (1+y)^9=1^9+y^9 from add_pow_char_pow _ _ 3 2,one_pow,one_pow] at b
  have c : x+x^27=y+y^9 := by linear_combination b - a
  have w : (x-y)*(x-y^9)=0 := by linear_combination x*c - a
  rcases mul_eq_zero.mp w with w|w
  · have u := sub_eq_zero.mp w
    rw [u,v] at c
    have z := (add_left_cancel c).symm
    exact ⟨u,(congrArg (· ^ 3) z.symm).trans (by rw [← pow_mul];exact v)⟩
  have u := sub_eq_zero.mp w
  rw [u,pow_right_comm,v,add_comm y (y^9)] at c
  have z := add_left_cancel c
  refine ⟨u.trans z,?_⟩
  exact (congrArg (· ^ 3) z.symm).trans (by rw [← pow_mul];exact v)

theorem peak_cap (p : B^27=B) (q : D^27=D)
    (a : A^28=B^10) (b : C^28=D^10) (c : (A+C)^28=(B+D)^10)
    (e : B≠0) (f : D≠0) : B+D=0 ∨ B-D=0 := by
  have n : A≠0 := by intro g;exact pow_ne_zero _ e (by rw [← a,g,zero_pow (by decide)])
  have v : (D/B)^27=D/B := by rw [div_pow,p,q]
  have w : (C/A)^28=(D/B)^10 := by rw [div_pow,div_pow,a,b]
  have t : (1+C/A)^28=(1+D/B)^10 := by
    rw [show 1+C/A=(A+C)/A by rw [add_div,div_self n],div_pow,c,a]
    rw [show 1+D/B=(B+D)/B by rw [add_div,div_self e],div_pow]
  have z := (peak_ratio v w t).2
  have r : (D/B)^2=1 := by
    apply mul_right_cancel₀ (div_ne_zero f e)
    rw [← pow_succ,one_mul,z]
  rcases sq_eq_one_iff.mp r with r|r
  · exact Or.inr (sub_eq_zero.mpr ((div_eq_one_iff_eq e).mp r).symm)
  left
  have u : D= -B := by simpa only [neg_one_mul] using (div_eq_iff e).mp r
  rw [u,add_neg_cancel]

def peakDelta (A B : K) := A^28-B^10

theorem peak_parallelogram (A B C D : K) :
    peakDelta A B+peakDelta C D+peakDelta (A+C) (B+D)+peakDelta (A-C) (B-D)=0 := by
  have a : (B+D)^10+(B-D)^10= -(B^10+D^10) := by
    rw [pow_succ (B+D) 9,pow_succ (B-D) 9,
      show (B+D)^9=B^9+D^9 from add_pow_char_pow _ _ 3 2,
      show (B-D)^9=B^9-D^9 from sub_pow_char_pow (p:=3) B D 2,← plane_double (B^10+D^10)]
    ring
  unfold peakDelta
  linear_combination peak_pair_sum A C - a

end FormalResearch.Discrete.Tight.Packed
