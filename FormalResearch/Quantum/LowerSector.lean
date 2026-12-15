import FormalResearch.Quantum.LowerPolygon

/-!
# Nested support polygons and the BSC branch

Use R = 2d/3 and S = e before normalizing the first coordinate.
The resulting feasible regions nest monotonically in the ratio.
For h(x)h(z) ≥ 8 enlarge the second region to the exact dual.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

variable {a b c k x y z t d e f g L T : ℝ}

theorem slope_mono (ab : a ≤ b) (hi : b ≤ 1) : slope a ≤ slope b :=
  shape_incr (by linarith) (by linarith)

theorem slope_low (lo : dualGap ≤ a) (hi : a ≤ 1) : 1 ≤ slope a := by
  have t := slope_mono lo hi
  norm_num [dualGap,slope,shape] at t
  exact t

structure Sector (a b x y L : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  first : y+slope b*x ≤ L
  second : x+dualGap*slope a*y ≤ a*L

theorem Pair.sector (s : Pair x y) (r : Feasible (h x) d e) :
    Sector (ratio x y) (ratio y x) (2*d/3) e (width x) := by
  refine ⟨by linarith [r.dn],r.en,s.support r,?_⟩
  have t := r.dual
  rw [← s.dual] at t
  have u := s.flip.support t
  have hp := h_pos s.x0
  field_simp at u
  unfold dualGap
  linarith [s.width_eq]

theorem Sector.widen (p : RatioPair a b) (r : Sector a b x y L)
    (ac : a ≤ c) (kb : k ≤ b) : Sector c k x y L := by
  have h : y ≤ L := by
    linarith [r.first,mul_nonneg (zero_le_one.trans (slope_low p.bl p.bh)) r.xn]
  have z : dualGap*(slope c-slope a) ≤ c-a := by
    have low := p.al
    unfold dualGap at low
    unfold dualGap slope shape
    linarith [mul_nonneg (sub_nonneg.mpr ac) (by linarith : 0 ≤ 9*c/2-1 + (9*a/2-1))]
  refine ⟨r.xn,r.yn,?_,?_⟩
  · linarith [r.first,mul_le_mul_of_nonneg_right (slope_mono kb p.bh) r.xn]
  · linarith [r.second,mul_le_mul_of_nonneg_right z r.yn,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ac)]

theorem Sector.normalize (p : RatioPair a b) (r : Sector a b x y L) :
    Poly a b (x/a) y L := by
  refine ⟨div_nonneg r.xn p.pos.le,r.yn,?_,?_⟩
  · rw [p.line_eq,mul_comm a _,mul_assoc,mul_div_cancel₀ _ p.pos.ne',add_comm]
    exact r.first
  · rw [p.flip.line_eq]
    apply le_of_mul_le_mul_left _ p.pos
    rw [mul_add,mul_div_cancel₀ _ p.pos.ne',← mul_assoc,← mul_assoc,p.prod]
    exact r.second

theorem Sector.product (p : RatioPair a b) (s : Sector a b x y L)
    (r : Sector b a z t T) :
    (9/2)*x*z + y*t + x*t + y*z ≤ L*T := by
  have h := Poly.product p (s.normalize p) (r.normalize p.flip)
  have f : x/a*(z/b) = 9/2*x*z := by
    rw [div_mul_div_comm,p.prod,dualGap]
    ring
  rw [f,mul_div_cancel₀ _ p.pos.ne',mul_comm b y,mul_assoc y b,mul_div_cancel₀ _ p.flip.pos.ne'] at h
  exact h

def rawGap (d e f g : ℝ) := 12*d*f + 4*(d*g+e*f) + 6*e*g

theorem Pair.bsc (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    (p : 8 ≤ h x * h z) :
    rawGap d e f g ≤ 6*width x*width z := by
  have yz : y ≤ z := by
    rw [← h_compare s.y0 r.x0,s.dual,div_le_iff₀ (h_pos s.x0),mul_comm]
    exact p
  have tx := s.flip.antitone r yz
  have w := (r.sector v).widen r.ratios (s.flip.ratio_anti r yz) (r.flip.ratio_anti s tx)
  have q := Sector.product s.ratios (s.sector u) w
  unfold rawGap
  linarith

theorem bsc_identity (x z : ℝ) :
    7*(h (x*z)-1) = (h x-1)*(h z-1)+6*width x*width z := by
  unfold h width
  ring

theorem Pair.scaled_bsc (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    {w : ℝ} (m : 7*(w-1) = (h x-1)*(h z-1)+rawGap d e f g)
    (p : 8 ≤ h x * h z) : w ≤ h (x*z) := by
  linarith [s.bsc r u v p,bsc_identity x z]

theorem Pair.scaled_psc (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    {w : ℝ} (m : 7*(w-1) = (h x-1)*(h z-1)+rawGap d e f g)
    (p : h x * h z ≤ 8) : w ≤ h x*h z*h (y*t)/8 := by
  have a := u.dual
  have b := v.dual
  rw [← s.dual] at a
  rw [← r.dual] at b
  have hx := h_pos s.x0
  have hz := h_pos r.x0
  have mn : 7*(8*w/(h x*h z)-1) = (h y-1)*(h t-1) +
      rawGap (2*e/h x) (4*d/h x) (2*g/h z) (4*f/h z) := by
    rw [s.dual,r.dual]
    unfold rawGap at m ⊢
    field_simp
    linarith
  have pr : 8 ≤ h y * h t := by
    rw [s.dual,r.dual,div_mul_div_comm,le_div_iff₀ (mul_pos hx hz)]
    linarith
  have q := s.flip.scaled_bsc r.flip a b mn pr
  rw [div_le_iff₀ (mul_pos hx hz)] at q
  linarith

end FormalResearch.Quantum.Renyi.Lower
