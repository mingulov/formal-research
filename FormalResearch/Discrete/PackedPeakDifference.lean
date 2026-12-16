import FormalResearch.Discrete.PackedPeakConjugate

/-!
# The second radical vector determines a trace-zero parameter
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]
  {u v y : K}

theorem peak_difference (q : Fintype.card K=729) (a : u≠0) (b : v^27=v)
    (e : peakLinear u v 1=0) (d : y^3≠y) (h : peakLinear u v y=0) :
    ∃ z : K, z≠0 ∧ z^27=z ∧ peakTr z=0 ∧ (u*z)^2=1 := by
  obtain ⟨w,r⟩ := peak_fixed q b e
  let z := y^27-y^9
  have n : z≠0 := by
    have m : z=(y^3-y)^9 := by
      rw [show (y^3-y)^9=(y^3)^9-y^9 from sub_pow_char_pow (p:=3) _ _ 2,← pow_mul]
    exact m.trans_ne (pow_ne_zero _ (sub_ne_zero.mpr d))
  have c : z^3=y^81-y^27 := by unfold z;rw [sub_pow_char (p:=3),← pow_mul,← pow_mul]
  have t : (u*z)^2=1 := by
    rw [peakLinear,r,show u^81=u^3 by rw [show 81=27*3 by decide,pow_mul,w]] at h
    apply mul_left_cancel₀ (mul_ne_zero a n)
    rw [mul_one,← pow_succ',mul_pow,c]
    unfold z
    linear_combination h
  have g : z^27=z := by
    have f : (u*z)^27=u*z := by
      rcases sq_eq_one_iff.mp t with m|m <;> rw [m] <;> norm_num
    rw [mul_pow,w] at f
    exact mul_left_cancel₀ a f
  have l := peak_lift (y:=y) q g
  refine ⟨z,n,g,?_,t⟩
  unfold z
  rw [peak_tr_sub,l,show y^9=(y^3)^3 by rw [← pow_mul],peak_tr_cube,peak_tr_cube,
    peak_tr_base l,peak_tr_base l,sub_self]

omit [Fintype K] [CharP K 3] in
theorem peak_signed {z : K} (v : z^27=z) (t : peakTr z=0) :
    z^10+(z^10)^3= -z^28 := by
  have a : (z^10)^3=z*z^3 := by
    rw [← pow_mul,show 10*3=27+3 by decide,pow_add,v]
  rw [a,pow_succ z 27,v]
  unfold peakTr at t
  linear_combination z*t

end FormalResearch.Discrete.Tight.Packed
