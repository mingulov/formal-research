import FormalResearch.Quantum.LowerCalibration

/-!
# Two supporting lines for the quartic feasible region

The strengthened moment estimate yields an affine bound with a
coefficient depending on the squared bias. A simpler polynomial
minorant expressed in the dual ratio makes the two lines compatible.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def coeff (x : ℝ) := (8+19*x)/(12+4*x)
def shape (z : ℝ) := 1+z/2-z^2/40
def slope (b : ℝ) := shape (9*b/2-1)
def cap (x : ℝ) := 7*x*(98+17*x)/(4*fac x)

variable {a b d e x y : ℝ}

theorem point.tangent (x0 : 0 ≤ x) (x1 : x ≤ 1) (dn : 0 ≤ d)
    (n : point (h x) d e) : e+coeff x*d ≤ width x := by
  let U := coordU (h x) d e
  have t : 2*U^2+U*d ≤ 2*(U-d-e) := n
  have eq : 7*U = 6*x+x^2+3*d+e := by unfold U coordU h; ring
  have up : (12+4*x)*(U-x) ≤ (4-x)*d := by
    rcases le_total U x with v|v
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr v))
        (mul_nonneg (by linarith) dn)
    · linarith [sq_nonneg (U-x),mul_nonneg (sub_nonneg.mpr v) dn]
  unfold coeff width
  field_simp
  linarith [congrArg (fun z : ℝ => z*x) eq]

theorem shape_incr (ab : a ≤ b) (hi : b ≤ 5) : shape a ≤ shape b := by
  unfold shape
  linarith [mul_nonneg (sub_nonneg.mpr ab) (by linarith : 0 ≤ 20-a-b)]

theorem Pair.cap_bound (s : Pair x y) : 9*ratio y x/2-1 ≤ cap x := by
  have xy : h x*y ≤ 1 := by
    have e : 8*y ≤ h y := by unfold h; nlinarith [sq_nonneg (1-y)]
    linarith [mul_le_mul_of_nonneg_left e (h_pos s.x0).le,s.eq]
  have r : 4*fac x * (9*ratio y x/2-1) = 3*h x*fac y - 4*fac x := by
    have d := (h_pos s.y0).ne'
    have f := (fac_pos s.x0).ne'
    unfold ratio
    field_simp
    linarith [congrArg (fun z : ℝ => z*fac y) s.eq]
  unfold cap
  rw [le_div_iff₀ (mul_pos (by norm_num) (fac_pos s.x0)),mul_comm _ (4*fac x),r]
  have f : fac y = 41+7*y+h y := by unfold fac h; ring
  rw [f]
  have g : fac x = 41+7*x+h x := by unfold fac h; ring
  rw [g]
  linarith [s.eq,show h x = 1+6*x+x^2 from rfl]

theorem cap_five (a : 0 ≤ x) (b : x ≤ 1) : cap x ≤ 5 := by
  rw [cap,div_le_iff₀ (mul_pos (by norm_num) (fac_pos a))]
  nlinarith [fac_low a]

theorem cap_minorant_strict (a : 0 < x) : shape (cap x) < 3/2*coeff x := by
  have e : 3/2*coeff x-shape (cap x) =
      7*x^2*(1223*x^3+14353*x^2+43280*x+6804)/(640*(x+3)*(x+6)^2*(x+7)^2) := by
    unfold coeff shape cap fac
    field_simp
    ring
  rw [← sub_pos,e]
  positivity

theorem cap_minorant (a : 0 ≤ x) : shape (cap x) ≤ 3/2*coeff x := by
  rcases a.eq_or_lt with h|h
  · norm_num [← h,shape,cap,coeff]
  · exact (cap_minorant_strict h).le

theorem Pair.minorant (s : Pair x y) : slope (ratio y x) ≤ 3/2*coeff x :=
  (shape_incr s.cap_bound (cap_five s.x0 s.x1)).trans (cap_minorant s.x0)

theorem Pair.support (s : Pair x y) (f : Feasible (h x) d e) :
    e+slope (ratio y x)*(2*d/3) ≤ width x := by
  linarith [mul_le_mul_of_nonneg_right s.minorant f.dn,
    point.tangent s.x0 s.x1 f.dn f.normal]

end FormalResearch.Quantum.Renyi.Lower
