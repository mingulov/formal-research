import FormalResearch.Quantum.ScalarErasure

/-!
# Quantitative scalar remainder without power series

Strip x²/2 off h. The residual r has r''(x)=x²/(1−x²), so the same
curvature-crossing argument applies both to r(x) ≤ r(1)x⁴ and to
r(x)r(y) ≤ r(1)r(xy). Together these imply the explicit remainder in
ERASURE.md §3. No summation or differentiation at ±1 is required.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Real Set

def tailMass : ℝ := log 2 - 1/2
def residual (x : ℝ) : ℝ := h x - x^2/2
def residualSlope (x : ℝ) : ℝ := dh x - x
def residualCurv (x : ℝ) : ℝ := x^2/(1-x^2)
def defect (x : ℝ) : ℝ := x^2 * (1-x^2)

theorem tailMass_pos : 0 < tailMass := by
  have v := Real.self_sub_one_lt_mul_log (show (0:ℝ) ≤ 2 by norm_num) (by norm_num)
  unfold tailMass
  linarith

theorem residual_cont : Continuous residual :=
  h_cont.sub ((continuous_id'.pow 2).div_const 2)

theorem residual_zero : residual 0 = 0 := by simp [residual,h_zero]
theorem residual_one : residual 1 = tailMass := by simp [residual,h_one,tailMass]
theorem residualSlope_zero : residualSlope 0 = 0 := by simp [residualSlope,dh]

theorem residual_derivs {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt residual (residualSlope x) x ∧
    HasDerivAt residualSlope (residualCurv x) x := by
  have h1 : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have z : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  constructor
  · convert! (h_deriv h1).sub ((hasDerivAt_pow 2 x).div_const 2) using 1
    unfold residualSlope
    norm_num
  · convert! (dh_deriv h1).sub (hasDerivAt_id' x) using 1
    unfold residualCurv
    field_simp
    ring

private theorem diff_sq {r s : ℝ} (hr : 0 < r) (hrs : r < s) : 0 < s^2-r^2 := by
  nlinarith [mul_pos (sub_pos.mpr hrs) (add_pos (hr.trans hrs) hr)]

private theorem denom {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-x^2 := by
  nlinarith [hx.1,hx.2]

private theorem residual_tilt {x y : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    x*y ∈ Ico (0:ℝ) 1 :=
  ⟨mul_nonneg hx.1 hy.1.le,lt_of_le_of_lt (mul_le_of_le_one_right hx.1 hy.2.le) hx.2⟩

private theorem gap_strict {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    residual x < tailMass*x^4 := by
  let f (z : ℝ) := tailMass*z^4 - residual z
  let g (z : ℝ) := 4*tailMass*z^3 - residualSlope z
  let k (z : ℝ) := 12*tailMass*z^2 - residualCurv z
  have fc : Continuous f := (continuous_const.mul (continuous_id'.pow 4)).sub residual_cont
  have f0 : f 0 = 0 := by simp [f,residual_zero]
  have f1 : f 1 = 0 := by simp [f,residual_one]
  have g0 : g 0 = 0 := by simp [g,residualSlope_zero]
  have fg (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    convert! ((hasDerivAt_pow 4 t).const_mul tailMass).sub
      (residual_derivs ⟨ht.1.le,ht.2⟩).1 using 1
    unfold g
    norm_num
    ring
  have gk (t) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt g (k t) t := by
    convert! ((hasDerivAt_pow 3 t).const_mul (4*tailMass)).sub (residual_derivs ht).2 using 1
    unfold k
    norm_num
    ring
  by_contra! hle
  obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing f g k fc f0 f1 g0 fg gk hx
    (sub_nonpos.mpr hle)
  have dp := denom (show r ∈ Ico (0:ℝ) 1 from ⟨hr.le,(hrs.trans hs)⟩)
  have dq := denom (show s ∈ Ico (0:ℝ) 1 from ⟨(hr.trans hrs).le,hs⟩)
  have first : 12*tailMass*(1-r^2) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr 2)
    have h := (le_div_iff₀ dp).mp (sub_nonpos.mp kr)
    linarith
  have last : 1 ≤ 12*tailMass*(1-s^2) := by
    apply le_of_mul_le_mul_right _ (pow_pos (hr.trans hrs) 2)
    have h := (div_le_iff₀ dq).mp (sub_nonneg.mp ks)
    linarith
  linarith only [first,last,mul_pos tailMass_pos (diff_sq hr hrs)]

theorem residual_le {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    residual x ≤ tailMass*x^4 := by
  have b : |x| ≤ 1 := abs_le.mpr hx
  have v : residual |x| ≤ tailMass*|x|^4 := by
    rcases (abs_nonneg x).eq_or_lt with e|e
    · simp [← e,residual_zero]
    rcases b.eq_or_lt with z|z
    · simp [z,residual_one]
    exact (gap_strict ⟨e,z⟩).le
  simpa only [residual,h_abs,sq_abs,show |x|^4=x^4 by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,sq_abs,pow_mul]] using v

private theorem product_strict {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    residual x * residual y < tailMass * residual (x*y) := by
  let f (z : ℝ) := tailMass*residual (z*y) - residual z * residual y
  let g (z : ℝ) := tailMass*(residualSlope (z*y)*y) - residualSlope z * residual y
  let k (z : ℝ) := tailMass*(residualCurv (z*y)*y*y) - residualCurv z * residual y
  have fc : Continuous f := (continuous_const.mul
    (residual_cont.comp (continuous_id'.mul continuous_const))).sub
      (residual_cont.mul continuous_const)
  have f0 : f 0 = 0 := by simp [f,residual_zero]
  have f1 : f 1 = 0 := by simp [f,residual_one]
  have g0 : g 0 = 0 := by simp [g,residualSlope_zero]
  have scale (t : ℝ) : HasDerivAt (fun z => z*y) y t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const y
  have fg (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have e : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
    exact (((residual_derivs (residual_tilt e hy)).1.comp t (scale t)).const_mul tailMass).sub
      ((residual_derivs e).1.mul_const (residual y))
  have gk (t) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt g (k t) t := by
    exact ((((residual_derivs (residual_tilt ht hy)).2.comp t (scale t)).mul_const y).const_mul
      tailMass).sub ((residual_derivs ht).2.mul_const (residual y))
  by_contra! hle
  obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing f g k fc f0 f1 g0 fg gk hx
    (sub_nonpos.mpr hle)
  have scaleK (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      k t * (1-t^2) * (1-(t*y)^2) =
      (tailMass*y^4*(1-t^2)-residual y*(1-(t*y)^2))*t^2 := by
    have e (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        (tailMass*((t*y)^2/b*y*y)-t^2/a*residual y)*a*b =
          (tailMass*y^4*a-residual y*b)*t^2 := by
      field_simp
    exact e _ _ (denom ht) (denom (residual_tilt ht hy))
  have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.le,hrs.trans hs⟩
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨(hr.trans hrs).le,hs⟩
  have dr := denom (residual_tilt hr' hy)
  have ds := denom (residual_tilt hs' hy)
  have a := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg kr (denom hr').le) dr.le
  have b := mul_nonneg (mul_nonneg ks (denom hs').le) ds.le
  rw [scaleK r hr'] at a
  rw [scaleK s hs'] at b
  have e := nonpos_of_mul_nonpos_left a (pow_pos hr 2)
  have d := nonneg_of_mul_nonneg_left b (pow_pos (hr.trans hrs) 2)
  have diff := mul_pos (mul_pos (mul_pos tailMass_pos (pow_pos hy.1 4)) (diff_sq hr hrs))
    (denom ⟨hy.1.le,hy.2⟩)
  linarith only [diff,mul_nonpos_of_nonpos_of_nonneg e ds.le,mul_nonneg d dr.le]


theorem residual_abs (x : ℝ) : residual |x| = residual x := by
  rw [residual,residual,h_abs,sq_abs]

private theorem residual_endpoint {x : ℝ} (hx : Endpoint x) (y : ℝ) :
    residual x * residual y = tailMass * residual (x*y) := by
  rcases hx with rfl|hx
  · simp [residual_zero]
  · rw [← residual_abs x,← residual_abs (x*y),abs_mul,hx,residual_one,one_mul,residual_abs]

theorem residual_product {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    residual x * residual y ≤ tailMass * residual (x*y) := by
  by_cases a : Endpoint x
  · exact (residual_endpoint a y).le
  by_cases b : Endpoint y
  · rw [mul_comm (residual x),mul_comm x]
    exact (residual_endpoint b x).le
  have inside {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (e : ¬Endpoint t) : |t| ∈ Ioo (0:ℝ) 1 :=
    ⟨abs_pos.mpr (fun z => e (Or.inl z)),
      (abs_le.mpr ht).lt_of_ne (fun z => e (Or.inr z))⟩
  have hlt := product_strict (inside hx a) (inside hy b)
  rw [← abs_mul,residual_abs,residual_abs,residual_abs] at hlt
  exact hlt.le

theorem defect_nonneg {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ defect x :=
  mul_nonneg (sq_nonneg _) (by nlinarith [hx.1,hx.2])

theorem defect_cont : Continuous defect :=
  (continuous_id'.pow 2).mul (continuous_const.sub (continuous_id'.pow 2))

theorem defect_le {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    tailMass * defect x ≤ tailMass*x^2 - residual x := by
  unfold defect
  linarith only [residual_le hx]

/-- The first-moment/second-moment remainder of §3 with its exact coefficient. -/
theorem h_remainder {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    h x * h y + tailMass/2 * defect x * defect y ≤ log 2 * h (x*y) := by
  have a := mul_le_mul (defect_le hx) (defect_le hy)
    (mul_nonneg tailMass_pos.le (defect_nonneg hy))
    ((mul_nonneg tailMass_pos.le (defect_nonneg hx)).trans (defect_le hx))
  have b := mul_le_mul_of_nonneg_left (residual_product hx hy)
    (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le
  apply le_of_mul_le_mul_left _ tailMass_pos
  unfold residual tailMass at a b
  unfold tailMass
  linarith only [a,b]

end FormalResearch.Quantum.Erasure
