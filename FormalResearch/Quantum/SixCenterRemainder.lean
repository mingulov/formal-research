import FormalResearch.Quantum.SixCenterForms

/-!
# Signs of four interpolation remainders

The same coefficient intervals cover the entire near-center
range. Strict signs use no numerical approximation to the root.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem Middle.term_lo {z t : ℝ} (m : Middle z) (a : z ≤ t) (i j : ℕ) :
    (24795762/100000000 : ℝ)^i*(24795762/100000000 : ℝ)^j ≤ t^i*z^j :=
  mul_le_mul (pow_le_pow_left₀ (by norm_num) (m.lo.trans a) i) (m.power_lo j)
    (by positivity) (pow_nonneg (m.pos.le.trans a) _)

theorem Middle.term_hi {z t : ℝ} (m : Middle z) (a : z ≤ t) (b : t ≤ 3/10) (i j : ℕ) :
    t^i*z^j ≤ (3/10:ℝ)^i*(24795763/100000000 : ℝ)^j :=
  mul_le_mul (pow_le_pow_left₀ (m.pos.le.trans a) b i) (m.power_hi j)
    (pow_nonneg m.pos.le _) (by positivity)

def sD0Rest (t z : ℝ) :=
  30*t^2*z^4+30*t^2*z^3-30*t^2*z^2-30*t^2*z^1-30*t^1*z^4-960*t^1*z^3-60*t^1*z^2+120*t^1*z^1-30*t^1*z^0-30*t^0*z^3+90*t^0*z^2-90*t^0*z^1+30*t^0*z^0

theorem sD0Rest_pos {z t : ℝ} (m : Middle z) (a : z ≤ t) (b : t ≤ 3/10) :
    0 < sD0Rest t z := by
  unfold sD0Rest
  linarith only [m.term_lo a 2 4,m.term_lo a 2 3,m.term_hi a b 2 2,m.term_hi a b 2 1,m.term_hi a b 1 4,m.term_hi a b 1 3,m.term_hi a b 1 2,m.term_lo a 1 1,m.term_hi a b 1 0,m.term_hi a b 0 3,m.term_lo a 0 2,m.term_hi a b 0 1]

def sD2Rest (t z : ℝ) :=
  120*t^2*z^4-120*t^2*z^3-120*t^1*z^4-3600*t^1*z^3-360*t^1*z^2+360*t^1*z^1-120*t^1*z^0-120*t^0*z^3+360*t^0*z^2-360*t^0*z^1+120*t^0*z^0

theorem sD2Rest_pos {z t : ℝ} (m : Middle z) (a : z ≤ t) (b : t ≤ 3/10) :
    0 < sD2Rest t z := by
  unfold sD2Rest
  linarith only [m.term_lo a 2 4,m.term_hi a b 2 3,m.term_hi a b 1 4,m.term_hi a b 1 3,m.term_hi a b 1 2,m.term_lo a 1 1,m.term_hi a b 1 0,m.term_hi a b 0 3,m.term_lo a 0 2,m.term_hi a b 0 1]

def sERest (t z : ℝ) :=
  135*t^2*z^3+90*t^2*z^2+15*t^2*z^1-135*t^1*z^3-105*t^1*z^2+15*t^1*z^1-15*t^1*z^0+15*t^0*z^2-30*t^0*z^1+15*t^0*z^0

theorem sERest_pos {z t : ℝ} (m : Middle z) (a : z ≤ t) (b : t ≤ 3/10) :
    0 < sERest t z := by
  unfold sERest
  linarith only [m.term_lo a 2 3,m.term_lo a 2 2,m.term_lo a 2 1,m.term_hi a b 1 3,m.term_hi a b 1 2,m.term_lo a 1 1,m.term_hi a b 1 0,m.term_lo a 0 2,m.term_hi a b 0 1]

def sMixRest (t z : ℝ) :=
  480*t^2*z^4-480*t^2*z^3-1500*t^2*z^2+1500*t^2*z^1-480*t^1*z^4-14400*t^1*z^3+60*t^1*z^2-60*t^1*z^1-480*t^1*z^0-480*t^0*z^3+1440*t^0*z^2-1440*t^0*z^1+480*t^0*z^0

theorem sMixRest_pos {z t : ℝ} (m : Middle z) (a : z ≤ t) (b : t ≤ 3/10) :
    0 < sMixRest t z := by
  unfold sMixRest
  linarith only [m.term_lo a 2 4,m.term_hi a b 2 3,m.term_hi a b 2 2,m.term_lo a 2 1,m.term_hi a b 1 4,m.term_hi a b 1 3,m.term_lo a 1 2,m.term_hi a b 1 1,m.term_hi a b 1 0,m.term_hi a b 0 3,m.term_lo a 0 2,m.term_hi a b 0 1]


end FormalResearch.Quantum.Renyi.Lower.Six
