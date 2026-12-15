import FormalResearch.Quantum.LowerSixCurve

/-!
# Secants on the order-six dual curve

An elementary hyperbola bounds the implicit cubic curve.
It also allows a matched pair of secant coefficients whose sum
is at most one. All estimates include the endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def fac (x : ℝ) := (x^2+15*x+15)*(x^2+16*x+31)
def slope (x : ℝ) := (1+7*x)/(4+7*x)

variable {x y z t : ℝ}

theorem fac_pos (a : 0 ≤ x) : 0 < fac x := by unfold fac; positivity

theorem Pair.hyperbola (s : Pair x y) : (1+7*x)*(1+7*y) ≤ 8 := by
  have a := s.x0
  have b := s.x1
  have p : 0 < 1+7*x := by positivity
  have w : 0 ≤ (1-x)/(1+7*x) := div_nonneg (by linarith) p.le
  have h₀ : 0 ≤ h x * h ((1-x)/(1+7*x)) - 32 := by
    have e : (1+7*x)^3*(h x*h ((1-x)/(1+7*x))-32) =
        96*x*(1-x)*(3*x^4+43*x^3+10*x^2+7*x+1) := by
      unfold h
      field_simp
      ring
    have n : 0 ≤ 1-x := by linarith
    have t : 0 ≤ (1+7*x)^3*(h x*h ((1-x)/(1+7*x))-32) := by
      rw [e]
      positivity
    exact nonneg_of_mul_nonneg_right t (by positivity)
  have e : y ≤ (1-x)/(1+7*x) :=
    (h_compare s.y0 w).mp (le_of_mul_le_mul_left (by linarith [s.eq]) (h_pos a))
  linarith [(le_div_iff₀ p).mp e]

theorem Pair.slopes (s : Pair x y) : slope x + slope y ≤ 1 := by
  have a := s.x0
  have b := s.y0
  unfold slope
  field_simp
  linarith [s.hyperbola]

def secant (x y : ℝ) :=
  4155+4773*x+x*(1-x)*(3*x^4+141*x^3+2446*x^2+15792*x+13223) +
    y*(5831+39693*x+33004*x^2+x*(1-x)*(3*x^3+246*x^2+886*x+886)) +
    y^2*(288+49*(1-x)+x*(1-x)*(115*x^2+1735*x+1861) +
      (1-y)*(7*x^4+109*x^3+165*x^2+67*x+4))

theorem secant_pos (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) :
    0 < secant x y := by
  have i : 0 ≤ 1-x := by linarith
  have j : 0 ≤ 1-y := by linarith
  unfold secant
  positivity

set_option maxHeartbeats 1000000 in
theorem secant_identity (a : 0 ≤ x) (y : ℝ) :
    slope x * fac x * (h y-h x) - h x * (fac y-fac x) =
      (y-x)*secant x y/(4+7*x) := by
  unfold slope
  field_simp
  unfold fac h secant
  ring

theorem Pair.ratio_bound (s : Pair x y) (r : Pair z t) (xz : x ≤ z) :
    h x * fac y * fac z ≤ h z * fac t * fac x := by
  have a : 0 ≤ (z-x)*secant x z/(4+7*x) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr xz)
      (secant_pos s.x0 s.x1 r.x0 r.x1).le) (by linarith [s.x0])
  rw [← secant_identity s.x0] at a
  have b : (t-y)*secant y t/(4+7*y) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (s.antitone r xz)) (secant_pos s.y0 s.y1 r.y0 r.y1).le)
      (by linarith [s.y0])
  rw [← secant_identity s.y0] at b
  have k : h z*(fac y-fac t) ≤ slope y*fac y*(h z-h x) := by
    apply le_of_mul_le_mul_left _ (h_pos s.y0)
    linarith only [mul_nonpos_of_nonneg_of_nonpos (h_pos r.x0).le b,
      congrArg (fun z => slope y*fac y*z) (r.eq.trans s.eq.symm)]
  have fx := fac_pos s.x0
  have fy := fac_pos s.y0
  have g : 0 ≤ h z-h x := sub_nonneg.mpr ((h_compare s.x0 r.x0).mpr xz)
  linarith only [mul_nonneg a fy.le,mul_le_mul_of_nonneg_right k fx.le,
    mul_le_mul_of_nonneg_right s.slopes (show 0 ≤ fac x*fac y*(h z-h x) by positivity)]


end FormalResearch.Quantum.Renyi.Lower.Six
