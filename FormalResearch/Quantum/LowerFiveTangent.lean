import FormalResearch.Quantum.LowerFiveCircle

/-!
# A linear slope relaxation from the circle

Via the duality circle, the slack in the relaxed tangent coefficient
is a positive multiple of 2c(x)c(y)−1, strict at every interior pair.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def slope (b : ℝ) := 1/2+2*b
def coeff (x : ℝ) := 2-3/2*circle x

variable {a b d e x y : ℝ}

theorem point.tangent (x0 : 0 ≤ x) (n : point (h x) d e) :
    e+coeff x*d ≤ width x := by
  let U := coordU (h x) d e
  have t : U^2 ≤ U-d-e := n
  have eq : 3*U = 2*x+x^2+2*d+e := by unfold U coordU h; ring
  unfold coeff circle width
  field_simp
  linarith [sq_nonneg (U-x),congrArg (fun z : ℝ => z*x) eq]

theorem Pair.slope_identity (s : Pair x y) :
    2*fac (circle x)*(2*coeff x-slope (ratio y x)) =
      6*circle y*(2*circle x*circle y-1) := by
  have hp := fac_pos s.x0
  unfold slope ratio coeff
  field_simp
  unfold fac
  linarith [s.unit,congrArg (fun z => z*circle x) s.unit]

theorem Pair.product_identity (s : Pair x y) :
    4*(circle x)^2*(circle y)^2-1 = (4*(circle x)^2-1)*(1-(circle x)^2) := by
  linarith [congrArg (fun z => z*(circle x)^2) s.unit]

theorem Pair.circle_bounds (s : Pair x y) : 1/2 ≤ circle x ∧ circle x ≤ 1 := by
  unfold circle
  rw [le_div_iff₀ (by linarith [s.x0]),div_le_iff₀ (by linarith [s.x0])]
  exact ⟨by linarith [s.x1],by linarith [s.x0]⟩

theorem Pair.minorant (s : Pair x y) : slope (ratio y x) ≤ 2*coeff x := by
  obtain ⟨l,r⟩ := s.circle_bounds
  have t : 1 ≤ 2*circle x*circle y := by
    have q : 0 ≤ 4*(circle x)^2*(circle y)^2-1 := by
      rw [s.product_identity]
      exact mul_nonneg (by nlinarith) (by nlinarith)
    nlinarith [mul_pos (circle_pos s.x0) (circle_pos s.y0),sq_nonneg (2*circle x*circle y)]
  have g : 0 ≤ 2*fac (circle x)*(2*coeff x-slope (ratio y x)) := by
    rw [s.slope_identity]
    exact mul_nonneg (mul_pos (by norm_num) (circle_pos s.y0)).le (sub_nonneg.mpr t)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right g (mul_pos (by norm_num) (fac_pos s.x0)))

theorem Pair.support (s : Pair x y) (f : Feasible (h x) d e) :
    e+slope (ratio y x)*(d/2) ≤ width x := by
  linarith [mul_le_mul_of_nonneg_right s.minorant f.dn,
    point.tangent s.x0 f.normal]

theorem Pair.minorant_strict (s : Pair x y) (p : 0 < width x) :
    slope (ratio y x) < 2*coeff x := by
  have x0 : 0 < x := by unfold width at p; nlinarith
  have x1 : x < 1 := by unfold width at p; nlinarith
  have l : 1/2 < circle x := (lt_div_iff₀ (by linarith : 0 < 1+x)).mpr (by linarith)
  have r : circle x < 1 := (div_lt_iff₀ (by linarith : 0 < 1+x)).mpr (by linarith)
  have t : 1 < 2*circle x*circle y := by
    have q : 0 < 4*(circle x)^2*(circle y)^2-1 := by
      rw [s.product_identity]
      exact mul_pos (by nlinarith) (by nlinarith)
    nlinarith [mul_pos (circle_pos s.x0) (circle_pos s.y0),sq_nonneg (2*circle x*circle y)]
  have g : 0 < 2*fac (circle x)*(2*coeff x-slope (ratio y x)) := by
    rw [s.slope_identity]
    exact mul_pos (mul_pos (by norm_num) (circle_pos s.y0)) (sub_pos.mpr t)
  exact sub_pos.mp (pos_of_mul_pos_right g (mul_pos (by norm_num) (fac_pos s.x0)).le)

end FormalResearch.Quantum.Renyi.Lower.Five
