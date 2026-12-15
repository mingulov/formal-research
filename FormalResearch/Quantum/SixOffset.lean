import FormalResearch.Quantum.SixNegative

/-!
# Centered coordinates for the unrestricted square

Use offsets from the binary symmetric (BSC) profile, not from
erasure. The first two coordinates are nonnegative by the smooth
envelope. The other four are commutator squares.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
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

def delta (l : Spectrum) (t : ℝ) : Offset :=
  ⟨t-(2*l.u+2*l.v+l.w)/5,l.q-t^3,l.u-l.w,l.u-4*l.v+3*l.w,l.x-l.z,l.x-4*l.y+3*l.z⟩

def spread (d : Offset) (t : ℝ) : Spectrum :=
  ⟨1,t-d.a+d.c/2+d.d/10,t-d.a-d.c/4-3*d.d/20,t-d.a-d.c/2+d.d/10,
    t^2+d.a-d.b/15+d.e/2+d.f/10,t^2+d.a-d.b/15-d.e/4-3*d.f/20,
    t^2+d.a-d.b/15-d.e/2+d.f/10,t^3+d.b⟩

def score (l r : Offset) :=
  30*l.a*r.a-l.a*r.b-l.b*r.a+16/15*l.b*r.b +
  21/8*(l.c*r.c+l.e*r.e) + 3/8*(l.c*r.d+l.d*r.c+l.e*r.f+l.f*r.e) +
  9/40*(l.d*r.d+l.f*r.f)

def tax (d : Offset) (t : ℝ) := 15*d.a+t*d.b

def loss (d : Offset) := (d.a^2+d.b^2)/125

def energy (d : Offset) := score d d

theorem delta_recover (l : Spectrum) (t : ℝ) (n : l.h = 1) (p : l.cost = h t) :
    spread (delta l t) t = l := by
  cases l
  simp only [Spectrum.cost,h] at p
  simp only [spread,delta,Spectrum.mk.injEq]
  exact ⟨n.symm,by ring,by ring,by ring,by linarith,by linarith,by linarith,by ring⟩

set_option maxHeartbeats 1800000 in
theorem spread_inner (l r : Offset) (t s : ℝ) :
    h (t*s) - (spread l t).inner (spread r s) =
      width s*tax l s + width t*tax r t - score l r := by
  simp only [h,width,spread,Spectrum.inner,tax,score]
  ring

structure Offset.Positive (l : Offset) : Prop where
  a : 0 ≤ l.a
  b : 0 ≤ l.b
  c : 0 ≤ l.c
  d : 0 ≤ l.d
  e : 0 ≤ l.e
  f : 0 ≤ l.f

theorem Side.positive_delta {t : ℝ} (s : Side A B (h t)) (t0 : 0 ≤ t) :
    (delta (portrait A B) t).Positive := by
  have pair := envelope s.a s.b s.norm t0 s.price
  have f := s.body.even 0 1 (-2)
  rw [cubicGram] at f
  refine ⟨sub_nonneg.mpr pair.1,sub_nonneg.mpr pair.2,sub_nonneg.mpr (spread_nn s.a s.b).1,
    s.body.gap,s.body.xz,?_⟩
  simp only [delta]
  linarith

end FormalResearch.Quantum.Renyi.Lower.Six
