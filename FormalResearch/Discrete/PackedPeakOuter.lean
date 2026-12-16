import FormalResearch.Discrete.PackedPeakSquare

/-!
# The optimal trace form in six ternary coordinates
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {i t : K}

theorem peak_tr_sub (a b : K) : peakTr (a-b)=peakTr a-peakTr b := by
  rw [eq_sub_iff_add_eq,← peak_tr_add,sub_add_cancel]

theorem peak_outer {a b : K} (x : a^27=a) (y : b^27=b) (p : i^2= -1) :
    peakAbs ((a+i*b)^10-(a+i*b)^28) =
      (peakTr a)^2-peakTr (b^2)-(peakTr b)^2 := by
  have v : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  let u := a+i*b
  have w : u^27=a-i*b := by
    unfold u
    rw [show (a+i*b)^27=a^27+(i*b)^27 from add_pow_char_pow _ _ 3 3,
      mul_pow,(peak_i p).2.2.1,x,y,neg_mul,sub_eq_add_neg]
  have j : u^28=a^2+b^2 := by
    rw [pow_succ,w]
    change (a-i*b)*(a+i*b)=_
    calc
      _ = a^2-i^2*b^2 := by ring
      _ = _ := by rw [p];ring
  have k : (u^28)^27=u^28 := by
    rw [j,show (a^2+b^2)^27=(a^2)^27+(b^2)^27 from add_pow_char_pow _ _ 3 3,
      pow_right_comm,pow_right_comm b,x,y]
  have r : u^10+(u^10)^27=b^10-a^10 := by
    rw [pow_right_comm u 10 27,w,pow_succ u 9,pow_succ (a-i*b) 9]
    unfold u
    rw [show (a+i*b)^9=a^9+(i*b)^9 from add_pow_char_pow _ _ 3 2,
      show (a-i*b)^9=a^9-(i*b)^9 from sub_pow_char_pow (p:=3) _ _ 2,mul_pow,
      (peak_i p).2.1]
    calc
      _ = b^10-a^10+3*(a^10-b^10)+2*(i^2+1)*b^10 := by ring
      _ = _ := by rw [p,v];ring
  have d : u^10-u^28+(u^10-u^28)^27=(a^2-a^10)+(b^10+b^2) := by
    rw [show (u^10-u^28)^27=(u^10)^27-(u^28)^27 from sub_pow_char_pow (p:=3) _ _ 3,k,
      sub_add_sub_comm,r,plane_double,j]
    ring
  change peakTr (u^10-u^28+(u^10-u^28)^27)=_
  rw [d,peak_tr_add,peak_tr_sub,peak_tr_add,peak_tr_sq x,peak_tr_sq y]
  calc
    _ = (peakTr a)^2-peakTr (b^2)-(peakTr b)^2+3*peakTr (b^2) := by ring
    _ = _ := by rw [v,zero_mul,add_zero]

variable [Algebra Trice K]

def peakQ (T : K →+ Trice) (x : K) := T (x^10-x^28)

theorem peak_coord {T : K →+ Trice} (r : PeakReader T) (h : t^3=t+1) (p : i^2= -1)
    (x : PeakSpace) :
    peakQ T (peakSpace t i x)=x.1.2.2^2+x.2.2.1^2-x.2.1*x.2.2.2 := by
  apply (algebraMap Trice K).injective
  rw [peakQ,r,peakSpace,peak_outer (peak_base h x.1).1 (peak_base h x.2).1 p,
    (peak_base h x.1).2,(peak_base h x.2).2,peak_base_sq h]
  simp only [map_add,map_sub,map_mul,map_pow]
  ring

end FormalResearch.Discrete.Tight.Packed
