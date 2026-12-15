import FormalResearch.Quantum.SixDualWords

/-!
# An eight-dimensional real profile for the sixth integer power

A weighted Euclidean pairing gives the exact XOR price. In these
coordinates, the block transform is a weighted Walsh isometry up
to the factor 32, without an unbounded dimension parameter.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


structure Spectrum where
  h : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  q : ℝ

def portrait (A B : Sq ι) : Spectrum :=
  ⟨(A^6).trace.re,sixU A B,sixV A B,sixW A B,sixX A B,sixY A B,sixZ A B,sixQ A B⟩

namespace Spectrum

def cost (l : Spectrum) := l.h+6*l.u+6*l.v+3*l.w+6*l.x+6*l.y+3*l.z+l.q

def inner (l r : Spectrum) :=
  l.h*r.h+6*l.u*r.u+6*l.v*r.v+3*l.w*r.w+6*l.x*r.x+6*l.y*r.y+3*l.z*r.z+l.q*r.q

def walsh (l : Spectrum) : Spectrum :=
  ⟨l.h+6*l.u+6*l.v+3*l.w+6*l.x+6*l.y+3*l.z+l.q,
   l.h+2*l.u+2*l.v+l.w-2*l.x-2*l.y-l.z-l.q,
   l.h+2*l.u-2*l.v-l.w+2*l.x-2*l.y-l.z+l.q,
   l.h+2*l.u-2*l.v-3*l.w-2*l.x+2*l.y+3*l.z-l.q,
   l.h-2*l.u+2*l.v-l.w-2*l.x+2*l.y-l.z+l.q,
   l.h-2*l.u-2*l.v+l.w+2*l.x+2*l.y-l.z-l.q,
   l.h-2*l.u-2*l.v+3*l.w-2*l.x-2*l.y+3*l.z+l.q,
   l.h-6*l.u+6*l.v-3*l.w+6*l.x-6*l.y+3*l.z-l.q⟩

def dilate (l : Spectrum) (c : ℝ) : Spectrum :=
  ⟨c*l.h,c*l.u,c*l.v,c*l.w,c*l.x,c*l.y,c*l.z,c*l.q⟩

theorem walsh_square (l : Spectrum) : l.walsh.walsh = l.dilate 32 := by
  simp only [walsh,dilate,Spectrum.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

set_option maxHeartbeats 1500000 in
theorem walsh_inner (l r : Spectrum) : l.walsh.inner r.walsh = 32*l.inner r := by
  simp only [walsh,inner]
  ring

theorem walsh_cost (l : Spectrum) : l.walsh.cost = 32*l.h := by
  change l.walsh.walsh.h = _
  rw [walsh_square]
  rfl

end Spectrum

variable {p q r : ℝ}

theorem Side.portrait_cost (s : Side A B p) : (portrait A B).cost = p := by
  rw [s.price,Spectrum.cost,portrait,s.norm,six]
  ring

theorem Joint.portrait_inner (u : Joint A B N E r) (s : Side A B p) (t : Side N E q) :
    (portrait A B).inner (portrait N E) = r := by
  rw [Joint,mass,sixth_expand,s.tensor_norm t,six_tensor s.a s.b] at u
  rw [Spectrum.inner,portrait,portrait,s.norm,t.norm]
  linarith

end FormalResearch.Quantum.Renyi.Lower.Six
