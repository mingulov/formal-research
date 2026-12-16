import FormalResearch.Discrete.PackedPeakRoot

/-!
# The order-27 trace in a ternary power basis
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev PeakTriple := Trice × Trice × Trice
abbrev PeakSpace := PeakTriple × PeakTriple

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] {i t : K}

def peakElt (t : K) (a b c : K) := a+b*t+c*t^2

def peakBase (t : K) (a : PeakTriple) :=
  peakElt t (algebraMap Trice K a.1) (algebraMap Trice K a.2.1) (algebraMap Trice K a.2.2)

def peakSpace (t i : K) (x : PeakSpace) :=
  peakBase t x.1+i*peakBase t x.2

omit [Algebra Trice K] in
theorem peak_shift (h : t^3=t+1) {a b c : K} (x : a^3=a) (y : b^3=b) (z : c^3=c) :
    (peakElt t a b c)^3=peakElt (t+1) a b c ∧
    (peakElt t a b c)^9=peakElt (t-1) a b c ∧
    (peakElt t a b c)^27=peakElt t a b c := by
  have e {n : ℕ} (p : a^(3^n)=a) (q : b^(3^n)=b) (r : c^(3^n)=c) :
      (peakElt t a b c)^(3^n)=peakElt (t^(3^n)) a b c := by
    simp only [peakElt,add_pow_char_pow,mul_pow,p,q,r,pow_right_comm t 2]
  have d (u : K) (w : u^3=u) (n : ℕ) : u^(3^n)=u := by
    induction n with
    | zero => simp
    | succ n m => rw [pow_succ,pow_mul,m,w]
  have f (n) := e (d a x n) (d b y n) (d c z n)
  have l := peak_t h
  refine ⟨?_,?_,?_⟩
  · rw [← h];exact f 1
  · rw [← l.1];exact f 2
  rw [show (peakElt t a b c)^27=peakElt (t^27) a b c from f 3,l.2]

theorem peak_base (h : t^3=t+1) (u : PeakTriple) :
    (peakBase t u)^27=peakBase t u ∧
    peakTr (peakBase t u)= -algebraMap Trice K u.2.2 := by
  let A := algebraMap Trice K
  have w (b : Trice) : A b^3=A b := by rw [← map_pow,ZMod.pow_card]
  obtain ⟨r,s,p⟩ := peak_shift h (w u.1) (w u.2.1) (w u.2.2)
  refine ⟨p,?_⟩
  change peakTr (peakElt t (A u.1) (A u.2.1) (A u.2.2))= -A u.2.2
  rw [peakTr,r,s]
  have v : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  calc
    _ = -(A u.2.2)+3*(peakElt t (A u.1) (A u.2.1) (A u.2.2)+A u.2.2) := by
      unfold peakElt;ring
    _ = _ := by rw [v,zero_mul,add_zero]

end FormalResearch.Discrete.Tight.Packed
