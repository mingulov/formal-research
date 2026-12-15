import FormalResearch.Quantum.LowerSixSecant

/-!
# Which sixth-order scalar branch dominates?

The centered binary price is width(x) width(z) times a positive
increasing bilinear polynomial. Combining that observation with
the secant bound compares the branches without inverse derivatives.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {x y z t p q : ℝ}

theorem Pair.width_eq (s : Pair x y) :
    h x * h x * (fac y * width y) = 32 * (fac x * width x) := by
  have e (u : ℝ) : fac u * width u = (h u-1)*(32-h u) := by
    unfold h fac width
    ring
  rw [e,e,s.dual]
  have a := h_pos s.x0
  field_simp

theorem Pair.width_le (s : Pair x y) (r : Pair z t) (xt : x ≤ t) :
    32 * (width x*width z) ≤ h x * h z * (width y*width t) := by
  have a := h_pos s.x0
  have b := h_pos r.x0
  have c := fac_pos s.x0
  have d := fac_pos r.x0
  have i : 0 ≤ width y := mul_nonneg s.y0 (sub_nonneg.mpr s.y1)
  have j : 0 ≤ width t := mul_nonneg r.y0 (sub_nonneg.mpr r.y1)
  have e := mul_le_mul_of_nonneg_right (s.ratio_bound r.flip xt)
    (show 0 ≤ h x*h z*h z*width y*width t by positivity)
  have g : (h x*h x*(fac y*width y))*(h z*h z*(fac t*width t)) ≤
      (h z*h t)*fac z*fac x*h x*h z*(width y*width t) := by
    linarith only [e]
  rw [s.width_eq,r.width_eq,r.eq] at g
  apply le_of_mul_le_mul_left _ (show 0 < 32*fac x*fac z by positivity)
  linarith only [g]

def kernel (x z : ℝ) := 16+x+z+2*x*z

theorem center (x z : ℝ) :
    31*(h (x*z)-1) = (h x-1)*(h z-1)+15*width x*width z*kernel x z := by
  unfold h width kernel
  ring

theorem Pair.compare (s : Pair x y) (r : Pair z t) (cut : h x*h z ≤ 32) :
    h (x*z) ≤ h x*h z*h (y*t)/32 := by
  have xt : x ≤ t := (h_compare s.x0 r.y0).mp
    (le_of_mul_le_mul_right (by linarith [r.eq]) (h_pos r.x0))
  have zy := s.antitone r.flip xt
  have a := s.x0
  have b := r.x0
  have c := h_pos a
  have d := h_pos b
  have u : 0 ≤ width y := mul_nonneg s.y0 (sub_nonneg.mpr s.y1)
  have v : 0 ≤ width t := mul_nonneg r.y0 (sub_nonneg.mpr r.y1)
  have l : kernel x z ≤ kernel y t := by
    unfold kernel
    linarith [mul_le_mul xt zy b r.y0]
  have w := mul_le_mul (s.width_le r xt) l
    (show 0 ≤ kernel x z by unfold kernel; positivity) (by positivity)
  have k : h x*h z*((h y-1)*(h t-1)+31) = 32*((h x-1)*(h z-1)+31) := by
    linarith only [congrArg (fun w => w*(h z*h t-h z)) s.eq,
      congrArg (fun w => w*(32-h x)) r.eq]
  linarith only [w,k,center x z,congrArg (fun w => h x*h z*w) (center y t)]

theorem high_price (a : 1 ≤ p) (b : p ≤ 32) (c : 1 ≤ q) (d : q ≤ 32)
    (cut : p*q ≤ 32) :
    h (pick p * pick q) ≤ p*q*h (pick (32/p)*pick (32/q))/32 := by
  have e := (pick_spec a b).2.2
  have f := (pick_spec c d).2.2
  have v := (dual_parameters a b).compare (dual_parameters c d) (by rwa [e,f])
  rwa [e,f] at v


end FormalResearch.Quantum.Renyi.Lower.Six
