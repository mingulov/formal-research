import FormalResearch.Quantum.SixCenterPoint

/-!
# Supporting forms of the central cone

A common cone will work throughout z ≤ t ≤ 3/10, where z is
the half-entropy squared bias. The displayed forms have integer
coefficients and no price denominators.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def sGap (l : Offset) := l.c-l.d+l.e-l.f

def sA (l : Offset) (z : ℝ) := 144*l.a-6*l.b-45*z*l.c-3*z*l.d-15*l.e-l.f

def sD0 (l : Offset) (W z : ℝ) :=
  (30-90*z-300*z^2+780*z^3+510*z^4+30*z^5)*W +
  (600*z^2-600*z^3)*l.a +
  (32*z+8*z^2-40*z^3)*l.b +
  (-45*z+45*z^2)*l.c +
  (-3*z+3*z^2)*l.d +
  (-45*z+45*z^2)*l.e +
  (-3*z+3*z^2)*l.f

def sD2 (l : Offset) (W z : ℝ) :=
  (120-480*z-240*z^2+2520*z^3+1800*z^4+120*z^5)*W +
  (360*z+840*z^2-1200*z^3)*l.a +
  (-8*z-40*z^2+48*z^3)*l.b +
  (-165*z-75*z^2+240*z^3)*l.c +
  (21*z-69*z^2+48*z^3)*l.d +
  (-45*z-195*z^2+240*z^3)*l.e +
  (-3*z-45*z^2+48*z^3)*l.f

def sE (l : Offset) (W z : ℝ) :=
  (15-60*z-30*z^2+180*z^3+135*z^4)*W +
  (90*z+180*z^2-30*z^3)*l.a +
  (-18*z-100*z^2-138*z^3)*l.b +
  (-45*z+30*z^2+15*z^3)*l.c +
  (-27*z+42*z^2-15*z^3)*l.d +
  (45*z+90*z^2-255*z^3)*l.e +
  (27*z+30*z^2-33*z^3)*l.f

def sMix (l : Offset) (W z : ℝ) :=
  (480-420*z-960*z^2+8580*z^3+7200*z^4+480*z^5)*W +
  (-60*z+4860*z^2-4800*z^3)*l.a +
  (-1532*z+1340*z^2+192*z^3)*l.b +
  (-1035*z+75*z^2+960*z^3)*l.c +
  (-141*z-51*z^2+192*z^3)*l.d +
  (-2805*z+1845*z^2+960*z^3)*l.e +
  (-387*z+195*z^2+192*z^3)*l.f

structure Near (l : Offset) (W z : ℝ) : Prop where
  g5 : 0 ≤ gap5 l W
  g6 : 0 ≤ sGap l
  a1 : 0 ≤ sA l z
  d0 : 0 ≤ sD0 l W z
  d2 : 0 ≤ sD2 l W z
  db : 0 ≤ sE l W z
  mix : 0 ≤ sMix l W z

end FormalResearch.Quantum.Renyi.Lower.Six
