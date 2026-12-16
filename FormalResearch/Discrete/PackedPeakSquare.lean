import FormalResearch.Discrete.PackedPeakCoordinates

/-!
# The quadratic trace of a base triple
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] {i t : K}

omit [Algebra Trice K] in
theorem peak_elt_sq (h : t^3=t+1) (a b c : K) :
    (peakElt t a b c)^2 =
      peakElt t (a^2-b*c) (c^2-a*b-b*c) (b^2+c^2-a*c) := by
  have v : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  unfold peakElt
  calc
    _ = (a^2-b*c)+(c^2-a*b-b*c)*t+(b^2+c^2-a*c)*t^2+
      (t^3-(t+1))*(2*b*c+c^2*t)+3*(a*b*t+a*c*t^2+b*c*(t+1)) := by ring
    _ = _ := by rw [h,v];ring

theorem peak_base_sq (h : t^3=t+1) (u : PeakTriple) :
    peakTr ((peakBase t u)^2)=
      algebraMap Trice K (u.1*u.2.2-u.2.1^2-u.2.2^2) := by
  rcases u with ⟨a,b,c⟩
  have g := (peak_base h (a^2-b*c,c^2-a*b-b*c,b^2+c^2-a*c)).2
  simp only [peakBase,map_add,map_sub,map_mul,map_pow] at g ⊢
  rw [peak_elt_sq h,g];ring

omit [Algebra Trice K] in
theorem peak_tr_sq {a : K} (d : a^27=a) : peakTr (a^10)=peakTr (a^2)-(peakTr a)^2 := by
  have c : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  have p : (a^10)^3=a*a^3 := by rw [← pow_mul,show 10*3=27+3 by decide,pow_add,d]
  have q : (a^10)^9=a^3*a^9 := by
    rw [show 9=3*3 by decide,pow_mul,p,mul_pow,← pow_mul]
  unfold peakTr
  rw [p,q,pow_right_comm a 2 3,pow_right_comm a 2 9]
  calc
    _ = (a^2+(a^3)^2+(a^9)^2)-(a+a^3+a^9)^2+3*(a*a^3+a*a^9+a^3*a^9) := by ring
    _ = _ := by rw [c];ring

end FormalResearch.Discrete.Tight.Packed
