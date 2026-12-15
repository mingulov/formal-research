import FormalResearch.Quantum.ProbeParameters

/-!
# Sharp one-noise scalar certificate

Write G(x,y) = L h(xy) - h(x)h(y), D(t) = L t² - h(t), L = log 2.
For 0 < t,u < 1 the product G(t,x)G(u,y) is bounded by

    max(D(t)h(u),h(t)D(u)) G(x,y).

Compare G(y,x) with G(t,x) at the endpoint x = 1 when y ≤ t,
and at x = 0 when y ≥ t. Both comparisons follow by ruling out an
upward curvature crossing; no positive-series exchange is needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Real Set

def kernel (t x : ℝ) := log 2 * h (t*x) - h t * h x
def envelope (t : ℝ) := log 2 * t^2 - h t
def probeCap (t u : ℝ) := max (envelope t*h u) (h t*envelope u)

theorem kernel_comm (x y : ℝ) : kernel x y = kernel y x := by
  rw [kernel,kernel,mul_comm x y,mul_comm (h x)]

theorem kernel_abs (x y : ℝ) : kernel |x| |y| = kernel x y := by
  simp only [kernel,← abs_mul,h_abs]

theorem kernel_zero (t : ℝ) : kernel t 0 = 0 := by simp [kernel,h_zero]
theorem kernel_one (t : ℝ) : kernel t 1 = 0 := by simp [kernel,h_one,mul_comm]

theorem kernel_cont (t : ℝ) : Continuous (kernel t) :=
  (continuous_const.mul (h_cont.comp (continuous_const.mul continuous_id'))).sub
    (continuous_const.mul h_cont)

theorem envelope_pos {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < envelope t := by
  have e := defect_le (show t ∈ Icc (-1:ℝ) 1 from ⟨by linarith [ht.1],ht.2.le⟩)
  have a : 0 < defect t := mul_pos (pow_pos ht.1 _) (by nlinarith [ht.1,ht.2])
  have b := (mul_pos tailMass_pos a).trans_le e
  unfold envelope
  unfold tailMass residual at b
  linarith

theorem probeCap_pos {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    0 < probeCap t u :=
  (mul_pos (envelope_pos ht) (h_pos_inside hu)).trans_le (le_max_left _ _)

theorem kernel_nonneg {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    0 ≤ kernel x y := sub_nonneg.mpr (h_product hx hy).1

private theorem asUnit {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : x ∈ Icc (-1:ℝ) 1 :=
  ⟨by linarith [hx.1],hx.2.le⟩

private theorem no_upcross {t y r s a b : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (lt : t < y) (hr : 0 < r) (hrs : r < s) (hs : s < 1) (ha : 0 < a)
    (first : a / probeDen t r ≤ b / probeDen y r)
    (last : b / probeDen y s ≤ a / probeDen t s) : False := by
  have rr : r ∈ Icc (0:ℝ) 1 := ⟨hr.le,(hrs.trans hs).le⟩
  have ss : s ∈ Icc (0:ℝ) 1 := ⟨(hr.trans hrs).le,hs.le⟩
  have pr := probeDen_pos ht rr
  have ps := probeDen_pos ht ss
  have e := (div_le_div_iff₀ pr (probeDen_pos hy rr)).mp first
  have f := (div_le_div_iff₀ (probeDen_pos hy ss) ps).mp last
  have z : a * (probeDen y r * probeDen t s - probeDen y s * probeDen t r) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right e ps.le,mul_le_mul_of_nonneg_right f pr.le]
  unfold probeDen at z
  linarith only [z,mul_pos ha (mul_pos (probe_sq_cross ht.1 lt) (probe_sq_cross hr hrs))]

theorem kernel_small {x y t : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (ord : y ≤ t) :
    kernel t x * h y ≤ kernel y x * h t := by
  rcases ord.eq_or_lt with rfl|ord
  · exact le_rfl
  let f (z : ℝ) := h (y*z) * h t - h (t*z) * h y
  let g (z : ℝ) := dh (y*z)*y * h t - dh (t*z)*t * h y
  let k (z : ℝ) := y^2/probeDen y z * h t - t^2/probeDen t z * h y
  have fc : Continuous f :=
    ((h_cont.comp (continuous_const.mul continuous_id')).mul continuous_const).sub
      ((h_cont.comp (continuous_const.mul continuous_id')).mul continuous_const)
  have f0 : f 0 = 0 := by simp [f,h_zero]
  have f1 : f 1 = 0 := by simp [f,mul_comm]
  have g0 : g 0 = 0 := by simp [g,dh]
  have fg (z) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g z) z :=
    ((probe_derivs hy (Ioo_subset_Icc_self hz)).1.mul_const _).sub
      ((probe_derivs ht (Ioo_subset_Icc_self hz)).1.mul_const _)
  have gk (z) (hz : z ∈ Ico (0:ℝ) 1) : HasDerivAt g (k z) z :=
    ((probe_derivs hy (Ico_subset_Icc_self hz)).2.mul_const _).sub
      ((probe_derivs ht (Ico_subset_Icc_self hz)).2.mul_const _)
  have v : 0 < f x := by
    by_contra! hle
    obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing f g k fc f0 f1 g0 fg gk hx hle
    simp only [k,div_mul_eq_mul_div,sub_nonpos,sub_nonneg] at kr ks
    exact no_upcross hy ht ord hr hrs hs (mul_pos (pow_pos hy.1 2) (h_pos_inside ht)) kr ks
  unfold kernel
  unfold f at v
  linarith only [mul_pos (Real.log_pos (show (1:ℝ) < 2 by norm_num)) v]

def kernelD (t z : ℝ) := log 2 * (dh (t*z)*t) - h t * dh z
def kernelDD (t z : ℝ) := log 2 * (t^2/probeDen t z) - h t * (1/(1-z^2))

theorem kernel_derivs {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ico (0:ℝ) 1) :
    HasDerivAt (kernel t) (kernelD t z) z ∧ HasDerivAt (kernelD t) (kernelDD t z) z := by
  have v : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hz.1],hz.2⟩
  have p := probe_derivs ht (Ico_subset_Icc_self hz)
  exact ⟨(p.1.const_mul _).sub ((h_deriv v).const_mul _),
    (p.2.const_mul _).sub ((dh_deriv v).const_mul _)⟩

theorem kernelDD_scale {t z : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hz : z ∈ Ico (0:ℝ) 1) :
    (1-z^2) * kernelDD t z = envelope t - log 2 * z^2 * (defect t / probeDen t z) := by
  have d := probeDen_pos ht (Ico_subset_Icc_self hz)
  have e : 0 < 1-z^2 := by nlinarith [hz.1,hz.2]
  unfold kernelDD envelope defect
  field_simp
  unfold probeDen
  ring

theorem kernel_large {x y t : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (ord : t ≤ y) :
    kernel t x * envelope y ≤ kernel y x * envelope t := by
  rcases ord.eq_or_lt with rfl|ord
  · exact le_rfl
  let f (z : ℝ) := kernel y z * envelope t - kernel t z * envelope y
  let g (z : ℝ) := kernelD y z * envelope t - kernelD t z * envelope y
  let k (z : ℝ) := kernelDD y z * envelope t - kernelDD t z * envelope y
  have fc : Continuous f := ((kernel_cont y).mul continuous_const).sub
    ((kernel_cont t).mul continuous_const)
  have f0 : f 0 = 0 := by simp [f,kernel_zero]
  have f1 : f 1 = 0 := by simp [f,kernel_one]
  have g0 : g 0 = 0 := by simp [g,kernelD,dh]
  have fg (z) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g z) z :=
    ((kernel_derivs hy ⟨hz.1.le,hz.2⟩).1.mul_const _).sub
      ((kernel_derivs ht ⟨hz.1.le,hz.2⟩).1.mul_const _)
  have gk (z) (hz : z ∈ Ico (0:ℝ) 1) : HasDerivAt g (k z) z :=
    ((kernel_derivs hy hz).2.mul_const _).sub ((kernel_derivs ht hz).2.mul_const _)
  have sc (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) :
      (1-z^2) * k z = log 2*z^2 * (defect t*envelope y/probeDen t z -
        defect y*envelope t/probeDen y z) := by
    rw [show (1-z^2) * k z = ((1-z^2)*kernelDD y z)*envelope t -
      ((1-z^2)*kernelDD t z)*envelope y by unfold k; ring,
      kernelDD_scale ht hz,kernelDD_scale hy hz]
    ring
  apply sub_nonneg.mp
  by_contra! hle
  obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing f g k fc f0 f1 g0 fg gk hx hle.le
  have p := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-r^2 by
    nlinarith [hrs.trans hs]) kr
  have q := mul_nonneg (show 0 ≤ 1-s^2 by nlinarith [hr.trans hrs]) ks
  rw [sc r ⟨hr.le,hrs.trans hs⟩] at p
  rw [sc s ⟨(hr.trans hrs).le,hs⟩] at q
  have a : 0 < defect t := mul_pos (pow_pos ht.1 _) (by nlinarith [ht.1,ht.2])
  have b := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  exact no_upcross ht hy ord hr hrs hs (mul_pos a (envelope_pos hy))
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right p (mul_pos b (pow_pos hr _))))
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right q (mul_pos b (pow_pos (hr.trans hrs) _))))

theorem kernel_upper {t x : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    kernel t x ≤ h t * envelope x := by
  unfold kernel envelope
  linarith only [mul_lt_mul_of_pos_left (h_probe_quadratic ht hx)
    (Real.log_pos (show (1:ℝ) < 2 by norm_num))]

theorem kernel_interior {t u x y : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    kernel t x * kernel u y ≤ probeCap t u * kernel x y := by
  have p := kernel_nonneg (asUnit ht) (asUnit hx)
  have n := kernel_nonneg (asUnit hx) (asUnit hy)
  rcases le_total y t with e|e
  · have a := mul_le_mul_of_nonneg_right (kernel_small hx hy ht e) (envelope_pos hu).le
    have d := kernel_upper hy hu
    rw [kernel_comm y u] at d
    refine le_trans (mul_le_mul_of_nonneg_left d p) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) n)
    rw [kernel_comm y x] at a
    linarith only [a]
  have a := mul_le_mul_of_nonneg_right (kernel_large hx hy ht e) (h_pos_inside hu).le
  refine le_trans (mul_le_mul_of_nonneg_left (kernel_upper hu hy) p) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) n)
  rw [kernel_comm y x] at a
  linarith only [a]

theorem kernel_single {t u x y : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    kernel t x * kernel u y ≤ probeCap t u * kernel x y := by
  have p := mul_nonneg (probeCap_pos ht hu).le (kernel_nonneg hx hy)
  have endpoint (a : ℝ) {v : ℝ} (hv : Endpoint v) : kernel a v = 0 := by
    rw [kernel_comm,kernel,h_endpoint hv,sub_self]
  by_cases a : Endpoint x
  · rw [endpoint t a,zero_mul]; exact p
  by_cases b : Endpoint y
  · rw [endpoint u b,mul_zero]; exact p
  have inside {w : ℝ} (hw : w ∈ Icc (-1:ℝ) 1) (e : ¬Endpoint w) : |w| ∈ Ioo (0:ℝ) 1 :=
    ⟨abs_pos.mpr (fun z => e (Or.inl z)),
      (abs_le.mpr hw).lt_of_ne (fun z => e (Or.inr z))⟩
  have v := kernel_interior ht hu (inside hx a) (inside hy b)
  rw [← abs_of_pos ht.1,← abs_of_pos hu.1,kernel_abs,kernel_abs,kernel_abs,
    abs_of_pos ht.1,abs_of_pos hu.1] at v
  exact v

end FormalResearch.Quantum.Erasure
