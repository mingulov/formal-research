import FormalResearch.Quantum.SevenTriangle

/-!
# Secants on the order-seven dual curve

An elementary hyperbola bounds the implicit cubic curve.
It also allows a matched pair of secant coefficients whose sum
is at most one. All estimates include the endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def fac (x : ℝ) := (3+5*x+x^2)*(3+x)^2
def slope (x : ℝ) := (32*x^2+12*x+1)/(32*x^2+16*x+6)

variable {x y z t : ℝ}

theorem fac_pos (a : 0 ≤ x) : 0 < fac x := by unfold fac; positivity

theorem Pair.hyperbola (s : Pair x y) : (1+8*x)*(1+8*y) ≤ 9 := by
  have a := s.x0
  have b := s.x1
  have p : 0 < 1+8*x := by positivity
  have w : 0 ≤ (1-x)/(1+8*x) := div_nonneg (by linarith) p.le
  have h₀ : 0 ≤ h x * h ((1-x)/(1+8*x)) - 64 := by
    have e : (1+8*x)^3*(h x*h ((1-x)/(1+8*x))-64) =
        7*x*(1-x)*(559*x^4+2658*x^3+327*x^2+296*x+48) := by
      unfold h
      field_simp
      ring
    have n : 0 ≤ 1-x := by linarith
    have t : 0 ≤ (1+8*x)^3*(h x*h ((1-x)/(1+8*x))-64) := by
      rw [e]
      positivity
    exact nonneg_of_mul_nonneg_right t (by positivity)
  have e : y ≤ (1-x)/(1+8*x) :=
    (h_compare s.y0 w).mp (le_of_mul_le_mul_left (by linarith [s.eq]) (h_pos a))
  linarith [(le_div_iff₀ p).mp e]

theorem Pair.slopes (s : Pair x y) : slope x + slope y ≤ 1 := by
  have a := s.x0
  have b := s.y0
  unfold slope
  field_simp
  have e : 0 ≤ 1-x-y-8*x*y := by linarith [s.hyperbola]
  linarith only [mul_nonneg e
    (by positivity : 0 ≤ 16*x*y+4*x+4*y+3)]

def secant (x y : ℝ) :=
  63+126*(1-x)+3825*x^2+x^2*(1-x)*(28*x^4+511*x^3+3903*x^2+10291*x+2367) +
    y*(693+7704*x+35035*x^2+40211*x^3+1893*x^4+x^4*(1-x)*(1183+28*x)) +
    y^2*(117+315*x+x*(1-x)*(684+5240*x+7091*x^2+1372*x^3) +
      (1-y)*(224*x^5+1232*x^4+1274*x^3+578*x^2+142*x+6))

theorem secant_pos (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ y) (d : y ≤ 1) :
    0 < secant x y := by
  have i : 0 ≤ 1-x := by linarith
  have j : 0 ≤ 1-y := by linarith
  unfold secant
  positivity

set_option maxHeartbeats 1000000 in
theorem secant_identity (a : 0 ≤ x) (y : ℝ) :
    slope x * fac x * (h y-h x) - h x * (fac y-fac x) =
      (y-x)*secant x y/(32*x^2+16*x+6) := by
  unfold slope
  field_simp
  unfold fac h secant
  ring

theorem Pair.ratio_bound (s : Pair x y) (r : Pair z t) (xz : x ≤ z) :
    h x * fac y * fac z ≤ h z * fac t * fac x := by
  have a : 0 ≤ (z-x)*secant x z/(32*x^2+16*x+6) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr xz)
      (secant_pos s.x0 s.x1 r.x0 r.x1).le) (by have := s.x0; positivity)
  rw [← secant_identity s.x0] at a
  have b : (t-y)*secant y t/(32*y^2+16*y+6) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (s.antitone r xz)) (secant_pos s.y0 s.y1 r.y0 r.y1).le)
      (by have := s.y0; positivity)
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


theorem width_fac (x : ℝ) : 49*width x*fac x = (h x-1)*(64-h x) := by
  unfold width fac h
  ring

theorem Pair.width_eq (p : Pair x y) :
    64*width x*fac x = h x*h x*width y*fac y := by
  have a : h x * (h y-1) = 64-h x := by linarith only [p.eq]
  have b : h x * (64-h y) = 64*(h x-1) := by linarith only [p.eq]
  have e := congrArg₂ (· * ·) a b
  linarith only [width_fac x,congrArg (fun z => h x*h x*z) (width_fac y),e]

end FormalResearch.Quantum.Renyi.Lower.Seven
