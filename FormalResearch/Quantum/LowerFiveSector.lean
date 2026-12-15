import FormalResearch.Quantum.LowerFivePoly

/-!
# Nesting and the threshold at order five

Write R=d/2 and S=e. The direct and dual constraints produce
nested regions, just as at order four but with a linear slope.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {a b c k x y z t d e f g L T : ℝ}

theorem slope_mono (ab : a ≤ b) : slope a ≤ slope b := by unfold slope; linarith

theorem slope_low (lo : dualGap ≤ a) : 1 ≤ slope a := by
  unfold dualGap at lo
  unfold slope
  linarith

structure Sector (a b x y L : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  first : y+slope b*x ≤ L
  second : x+dualGap*slope a*y ≤ a*L

theorem Pair.sector (s : Pair x y) (r : Feasible (h x) d e) :
    Sector (ratio x y) (ratio y x) (d/2) e (width x) := by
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
    linarith [r.first,mul_nonneg (zero_le_one.trans (slope_low p.bl)) r.xn]
  have z : dualGap*(slope c-slope a) ≤ c-a := by
    have low := p.al
    unfold dualGap at low
    unfold dualGap slope
    linarith
  refine ⟨r.xn,r.yn,?_,?_⟩
  · linarith [r.first,mul_le_mul_of_nonneg_right (slope_mono kb) r.xn]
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
    4*x*z + y*t + x*t + y*z ≤ L*T := by
  have h := Poly.product p (s.normalize p) (r.normalize p.flip)
  have f : x/a*(z/b) = 4*x*z := by
    rw [div_mul_div_comm,p.prod,dualGap]
    ring
  rw [f,mul_div_cancel₀ _ p.pos.ne',mul_comm b y,mul_assoc y b,mul_div_cancel₀ _ p.flip.pos.ne'] at h
  exact h

def rawGap (d e f g : ℝ) := 2*d*f + (d*g+e*f) + 2*e*g

theorem Pair.bsc (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    (p : 16 ≤ h x * h z) :
    rawGap d e f g ≤ 2*width x*width z := by
  have yz : y ≤ z := by
    rw [← h_compare s.y0 r.x0,s.dual,div_le_iff₀ (h_pos s.x0),mul_comm]
    exact p
  have tx := s.flip.antitone r yz
  have w := (r.sector v).widen r.ratios (s.flip.ratio_anti r yz) (r.flip.ratio_anti s tx)
  have q := Sector.product s.ratios (s.sector u) w
  unfold rawGap
  linarith

theorem bsc_identity (x z : ℝ) :
    15*(h (x*z)-1) = (h x-1)*(h z-1)+50*width x*width z := by
  unfold h width
  ring

theorem Pair.scaled_bsc (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    {w : ℝ} (m : 15*(w-1) = (h x-1)*(h z-1)+25*rawGap d e f g)
    (p : 16 ≤ h x * h z) : w ≤ h (x*z) := by
  linarith [s.bsc r u v p,bsc_identity x z]

theorem Pair.scaled_psc (s : Pair x y) (r : Pair z t)
    (u : Feasible (h x) d e) (v : Feasible (h z) f g)
    {w : ℝ} (m : 15*(w-1) = (h x-1)*(h z-1)+25*rawGap d e f g)
    (p : h x * h z ≤ 16) : w ≤ h x*h z*h (y*t)/16 := by
  have a := u.dual
  have b := v.dual
  rw [← s.dual] at a
  rw [← r.dual] at b
  have hx := h_pos s.x0
  have hz := h_pos r.x0
  have mn : 15*(16*w/(h x*h z)-1) = (h y-1)*(h t-1) +
      25*rawGap (4*e/h x) (4*d/h x) (4*g/h z) (4*f/h z) := by
    rw [s.dual,r.dual]
    unfold rawGap at m ⊢
    field_simp
    linarith
  have pr : 16 ≤ h y * h t := by
    rw [s.dual,r.dual,div_mul_div_comm,le_div_iff₀ (mul_pos hx hz)]
    linarith
  have q := s.flip.scaled_bsc r.flip a b mn pr
  rw [div_le_iff₀ (mul_pos hx hz)] at q
  linarith

end FormalResearch.Quantum.Renyi.Lower.Five
