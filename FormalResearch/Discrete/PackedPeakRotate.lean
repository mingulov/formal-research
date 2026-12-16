import FormalResearch.Discrete.PackedPeakOuter

/-!
# A second copy in special relative position
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] {i t : K}

def peakStep (x : PeakTriple) : PeakTriple := (x.2.2,x.1+x.2.2,x.2.1)

def peakTurn (x : PeakSpace) : PeakSpace :=
  (peakStep x.1+peakStep (peakStep x.1)-peakStep x.2,
   peakStep x.1+peakStep x.2+peakStep (peakStep x.2))

def peakFactor (t i : K) := t+t^2+i*t

omit [CharP K 3] in
theorem peak_base_add (x y : PeakTriple) :
    peakBase t (x+y)=peakBase t x+peakBase t y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨u,v,w⟩
  change peakBase t (a+u,b+v,c+w)=_
  simp only [peakBase,peakElt,map_add]
  ring

omit [CharP K 3] in
theorem peak_base_sub (x y : PeakTriple) :
    peakBase t (x-y)=peakBase t x-peakBase t y := by
  rw [eq_sub_iff_add_eq,← peak_base_add,sub_add_cancel]

omit [CharP K 3] in
theorem peak_step (h : t^3=t+1) (x : PeakTriple) :
    peakBase t (peakStep x)=t*peakBase t x := by
  let A := algebraMap Trice K
  simp only [peakStep,peakBase,peakElt,map_add]
  calc
    _ = t*peakElt t (A x.1) (A x.2.1) (A x.2.2) + A x.2.2*(t+1-t^3) := by
      unfold peakElt A;ring
    _ = _ := by rw [h,sub_self,mul_zero,add_zero];rfl

omit [CharP K 3] in
theorem peak_turn (h : t^3=t+1) (p : i^2= -1) (x : PeakSpace) :
    peakSpace t i (peakTurn x)=peakFactor t i*peakSpace t i x := by
  simp only [peakSpace,peakTurn,peak_base_sub,peak_base_add,peak_step h,peakFactor]
  calc
    _ = (t+t^2+i*t)*(peakBase t x.1+i*peakBase t x.2)-
      (i^2+1)*t*peakBase t x.2 := by ring
    _ = _ := by rw [p];ring

omit [Algebra Trice K] in
theorem peak_factor_ne (h : t^3=t+1) (p : i^2= -1) : peakFactor t i≠0 := by
  have n : t≠0 := by intro a;simp [a] at h
  have a : (t+t^2)^27=t+t^2 := by
    rw [show (t+t^2)^27=t^27+(t^2)^27 from add_pow_char_pow _ _ 3 3,
      pow_right_comm t 2,(peak_t h).2]
  intro w
  have v : t+t^2= -(i*t) := eq_neg_of_add_eq_zero_left w
  rw [v,show (-(i*t))^27= -((i*t)^27) by ring,mul_pow,(peak_i p).2.2.1,
    (peak_t h).2,neg_mul,neg_neg] at a
  have e := add_eq_zero_iff_eq_neg.mpr a
  rw [plane_double,neg_eq_zero,mul_eq_zero] at e
  rcases e with b|b
  · simp [b] at p
  exact n b

end FormalResearch.Discrete.Tight.Packed
