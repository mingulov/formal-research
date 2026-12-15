import FormalResearch.Quantum.SevenDualWords

/-!
# A ten-dimensional profile retaining the chiral phase

The XOR pairing is indefinite: the imaginary coordinate carries
weight −14. Its Walsh eigenvalue in the doubled picture is 8.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


structure Spectrum where
  h : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  q : ℝ
  i : ℝ

def portrait (A B : Sq ι) : Spectrum :=
  ⟨(A^7).trace.re,sA A B,sB A B,sC A B,sD A B,sE A B,sF A B,sG A B,sH A B,sI A B⟩

namespace Spectrum

def cost (l : Spectrum) := l.h+7*l.a+7*l.b+7*l.c+7*l.d+14*l.e+7*l.f+7*l.g+7*l.q

def inner (l r : Spectrum) :=
  l.h*r.h+7*l.a*r.a+7*l.b*r.b+7*l.c*r.c+7*l.d*r.d+14*l.e*r.e+7*l.f*r.f+7*l.g*r.g+7*l.q*r.q-14*l.i*r.i

def walsh (l : Spectrum) : Spectrum :=
  ⟨l.h+7*l.a+7*l.b+7*l.c+7*l.d+14*l.e+7*l.f+7*l.g+7*l.q,
   l.h+3*l.a+3*l.b+3*l.c-l.d-2*l.e-l.f-l.g-5*l.q,
   l.h+3*l.a-l.b-l.c+3*l.d-2*l.e-l.f-5*l.g+3*l.q,
   l.h+3*l.a-l.b-5*l.c-l.d-2*l.e+3*l.f+3*l.g-l.q,
   l.h-l.a+3*l.b-l.c-l.d-2*l.e-5*l.f+3*l.g+3*l.q,
   l.h-l.a-l.b-l.c-l.d+6*l.e-l.f-l.g-l.q,
   l.h-l.a-l.b+3*l.c-5*l.d-2*l.e+3*l.f-l.g+3*l.q,
   l.h-l.a-5*l.b+3*l.c+3*l.d-2*l.e-l.f+3*l.g-l.q,
   l.h-5*l.a+3*l.b-l.c+3*l.d-2*l.e+3*l.f-l.g-l.q,
   8*l.i⟩

def dilate (l : Spectrum) (z : ℝ) : Spectrum :=
  ⟨z*l.h,z*l.a,z*l.b,z*l.c,z*l.d,z*l.e,z*l.f,z*l.g,z*l.q,z*l.i⟩

set_option maxHeartbeats 1300000 in
theorem walsh_square (l : Spectrum) : l.walsh.walsh = l.dilate 64 := by
  simp only [walsh,dilate,Spectrum.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

set_option maxHeartbeats 3300000 in
theorem walsh_inner (l r : Spectrum) : l.walsh.inner r.walsh = 64*l.inner r := by
  simp only [walsh,inner]
  ring

end Spectrum

variable {p q r : ℝ}

theorem Side.portrait_cost (s : Side A B p) : (portrait A B).cost = p := by
  rw [s.price,Spectrum.cost,portrait,s.norm,seven]
  ring

theorem Joint.portrait_inner (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) :
    (portrait A B).inner (portrait N E) = r := by
  rw [u.poly s t,seven_tensor s.a s.b,Spectrum.inner,portrait,portrait,s.norm,t.norm]
  ring


end FormalResearch.Quantum.Renyi.Lower.Seven

