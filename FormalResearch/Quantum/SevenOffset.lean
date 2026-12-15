import FormalResearch.Quantum.SevenSpectrum

/-!
# The seven real offsets at fixed price

Keep the imaginary part separately. Its contribution to the price deficit
has the sign of the product of the two imaginary parts.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


structure Offset where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ

def delta (l : Spectrum) (t : ℝ) : Offset :=
  ⟨t-(l.a+l.b+l.c)/3,l.q-t^3,l.a+l.b-2*l.c,l.a-3*l.b+2*l.c,l.d-2*l.e+l.g,l.d-l.f,l.f-l.g⟩

def spread (d : Offset) (t j : ℝ) : Spectrum :=
  ⟨1,t-d.a+5*d.c/12+d.d/4,t-d.a-d.c/12-d.d/4,t-d.a-d.c/3,
    t^2+(3*d.a-d.b+d.e+3*d.f+2*d.g)/5,t^2+(6*d.a-2*d.b-3*d.e+d.f-d.g)/10,
    t^2+(3*d.a-d.b+d.e-2*d.f+2*d.g)/5,t^2+(3*d.a-d.b+d.e-2*d.f-3*d.g)/5,t^3+d.b,j⟩

def score (l r : Offset) :=
  (4032*l.a*r.a-504*(l.a*r.b+l.b*r.a)+1008*l.b*r.b +
  245*l.c*r.c+105*(l.c*r.d+l.d*r.c+l.d*r.d) +
  252*l.e*r.e-84*(l.e*r.f+l.f*r.e)+84*(l.e*r.g+l.g*r.e) +
  588*(l.f*r.f+l.g*r.g)+252*(l.f*r.g+l.g*r.f))/120

def tax (d : Offset) (t : ℝ) := 21*d.a+7*t*d.b

def origin : Offset := ⟨0,0,0,0,0,0,0⟩
def Offset.add (l r : Offset) : Offset :=
  ⟨l.a+r.a,l.b+r.b,l.c+r.c,l.d+r.d,l.e+r.e,l.f+r.f,l.g+r.g⟩
def Offset.scaled (l : Offset) (z : ℝ) : Offset :=
  ⟨z*l.a,z*l.b,z*l.c,z*l.d,z*l.e,z*l.f,z*l.g⟩

theorem delta_recover (l : Spectrum) (t : ℝ) (n : l.h = 1) (p : l.cost = h t) :
    spread (delta l t) t l.i = l := by
  cases l
  simp only [Spectrum.cost,h] at p
  simp only [spread,delta,Spectrum.mk.injEq]
  exact ⟨n.symm,by ring,by ring,by ring,by linarith,by linarith,by linarith,by linarith,by ring,trivial⟩

set_option maxHeartbeats 2300000 in
theorem spread_inner (l r : Offset) (t s i j : ℝ) :
    h (t*s) - (spread l t i).inner (spread r s j) =
      width s*tax l s + width t*tax r t - score l r + 14*i*j := by
  simp only [h,width,spread,Spectrum.inner,tax,score]
  ring

structure Offset.Positive (l : Offset) : Prop where
  a : 0 ≤ l.a
  b : 0 ≤ l.b
  c : 0 ≤ l.c
  d : 0 ≤ l.d
  e : 0 ≤ l.e
  f : 0 ≤ l.f
  g : 0 ≤ l.g

def gramA (l : Offset) := (l.c-l.d)/4-2*l.e+l.g
def gramB (l : Offset) := l.c-l.f

def bend₀ (l : Offset) (t : ℝ) :=
  (324+1080*t)*l.a -108*l.b -270*t*l.c -90*t*l.d +48*l.e -96*l.f -24*l.g
def bend₁ (l : Offset) (t : ℝ) :=
  (36+120*t)*l.a -12*l.b +10*t*l.c +30*t*l.d -48*l.e +96*l.f +24*l.g
def bend₂ (l : Offset) (t : ℝ) :=
  (576+1920*t)*l.a -192*l.b +(15-80*t)*l.c +(-15+240*t)*l.d +132*l.e -384*l.f -516*l.g
def bend₃ (l : Offset) (t : ℝ) :=
  (144+480*t)*l.a -48*l.b -80*t*l.c -12*l.e +24*l.f -24*l.g

structure Tangent (l : Offset) (t : ℝ) : Prop where
  positive : l.Positive
  a : 0 ≤ gramA l
  b : 0 ≤ gramB l
  i : 0 ≤ bend₀ l t
  j : 0 ≤ bend₁ l t
  k : 0 ≤ bend₂ l t
  m : 0 ≤ bend₃ l t


end FormalResearch.Quantum.Renyi.Lower.Seven

