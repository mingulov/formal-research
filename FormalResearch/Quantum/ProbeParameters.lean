import FormalResearch.Quantum.ScalarRemainder

/-!
# Comparing entropy at two strictly interior attenuations

Both attenuations are arbitrary and strictly interior. A stronger
shape lemma for h(z)/z⁴ on the original smaller interval remains
available separately; the calibration proof does not need it.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set Real

structure ProbePair where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi
  inside : hi < 1

def quarterHalf : ProbePair := ⟨1/4,1/2,by norm_num,by norm_num,by norm_num⟩

def ProbePair.lower (q : ProbePair) :=
  (h q.hi * q.lo^2 - h q.lo * q.hi^2)/2

def ProbePair.upper (q : ProbePair) :=
  (h q.lo * (dh q.hi*q.hi) - h q.hi * (dh q.lo*q.lo))/2

def ProbePair.response (q : ProbePair) (x : ℝ) :=
  h q.hi * h (q.lo*x) - h q.lo * h (q.hi*x)

theorem ProbePair.hi_in (q : ProbePair) : q.hi ∈ Ioo (0:ℝ) 1 :=
  ⟨q.pos.trans q.lt,q.inside⟩

theorem ProbePair.lo_in (q : ProbePair) : q.lo ∈ Ioo (0:ℝ) 1 :=
  ⟨q.pos,q.lt.trans q.hi_in.2⟩

theorem h_pos_inside {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) : 0 < h w := by
  have a := Real.self_sub_one_lt_mul_log (show (0:ℝ) ≤ 1+w by linarith [hw.1])
    (by linarith [hw.1])
  have b := Real.self_sub_one_lt_mul_log (show (0:ℝ) ≤ 1-w by linarith [hw.2])
    (by linarith [hw.1])
  unfold h
  linarith

def probeDen (w x : ℝ) := 1-w^2*x^2

theorem probe_inside {w x : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    w*x ∈ Ioo (-1:ℝ) 1 :=
  ⟨by linarith [mul_nonneg hw.1.le hx.1],
    (mul_le_of_le_one_right hw.1.le hx.2).trans_lt hw.2⟩

theorem probeDen_pos {w x : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    0 < probeDen w x := by
  obtain ⟨a,b⟩ := probe_inside hw hx
  unfold probeDen
  nlinarith

theorem probe_derivs {w x : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun z => h (w*z)) (dh (w*x)*w) x ∧
    HasDerivAt (fun z => dh (w*z)*w) (w^2/probeDen w x) x := by
  have d : HasDerivAt (fun z => w*z) w x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul w
  have e := probe_inside hw hx
  refine ⟨(h_deriv e).comp x d,?_⟩
  convert! (((dh_deriv e).comp x d).mul_const w) using 1
  unfold probeDen
  rw [mul_pow]
  ring

theorem probe_sq_cross {r s : ℝ} (hr : 0 < r) (hrs : r < s) : 0 < s^2-r^2 := by
  nlinarith [mul_pos (sub_pos.mpr hrs) (add_pos (hr.trans hrs) hr)]

theorem h_probe_quadratic {w x : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    h (w*x) < h w*x^2 := by
  let f (z : ℝ) := h w*z^2 - h (w*z)
  let g (z : ℝ) := h w*(2*z) - dh (w*z)*w
  let k (z : ℝ) := h w*2 - w^2/probeDen w z
  have fc : Continuous f := (continuous_const.mul (continuous_id'.pow 2)).sub
    (h_cont.comp (continuous_const.mul continuous_id'))
  have f0 : f 0 = 0 := by simp [f,h_zero]
  have f1 : f 1 = 0 := by simp [f]
  have g0 : g 0 = 0 := by simp [g,dh]
  have fg (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    convert! ((hasDerivAt_pow 2 t).const_mul (h w)).sub
      (probe_derivs hw (Ioo_subset_Icc_self ht)).1 using 1
    simp [g]
  have gk (t) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt g (k t) t := by
    convert! (((hasDerivAt_id' t).const_mul 2).const_mul (h w)).sub
      (probe_derivs hw (Ico_subset_Icc_self ht)).2 using 1
    simp [k]
  by_contra! hle
  obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing f g k fc f0 f1 g0 fg gk hx
    (sub_nonpos.mpr hle)
  have d : probeDen w s < probeDen w r := by
    unfold probeDen
    linarith only [mul_pos (pow_pos hw.1 2) (probe_sq_cross hr hrs)]
  have ps := probeDen_pos hw (show s ∈ Icc (0:ℝ) 1 from ⟨(hr.trans hrs).le,hs.le⟩)
  exact (div_lt_div_of_pos_left (pow_pos hw.1 2) ps d).not_ge
    ((sub_nonneg.mp ks).trans (sub_nonpos.mp kr))

theorem h_probe_quartic {w x : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (small : 2*w^2 ≤ 1)
    (hx : x ∈ Ioo (0:ℝ) 1) : h w*x^4 < h (w*x) := by
  let f (z : ℝ) := h (w*z) - h w*z^4
  let g (z : ℝ) := dh (w*z)*w - h w*(4*z^3)
  let k (z : ℝ) := w^2/probeDen w z - h w*(12*z^2)
  have fc : Continuous f := (h_cont.comp (continuous_const.mul continuous_id')).sub
    (continuous_const.mul (continuous_id'.pow 4))
  have f0 : f 0 = 0 := by simp [f,h_zero]
  have f1 : f 1 = 0 := by simp [f]
  have g0 : g 0 = 0 := by simp [g,dh]
  have fg (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    convert! (probe_derivs hw (Ioo_subset_Icc_self ht)).1.sub
      ((hasDerivAt_pow 4 t).const_mul (h w)) using 1
  have gk (t) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt g (k t) t := by
    convert! (probe_derivs hw (Ico_subset_Icc_self ht)).2.sub
      (((hasDerivAt_pow 3 t).const_mul 4).const_mul (h w)) using 1
    unfold k
    ring
  by_contra! hle
  obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing f g k fc f0 f1 g0 fg gk hx
    (sub_nonpos.mpr hle)
  have pr := probeDen_pos hw (show r ∈ Icc (0:ℝ) 1 from ⟨hr.le,(hrs.trans hs).le⟩)
  have ps := probeDen_pos hw (show s ∈ Icc (0:ℝ) 1 from ⟨(hr.trans hrs).le,hs.le⟩)
  have r2 : r^2+s^2 < 2 := by nlinarith
  have d : 0 < 1-w^2*(r^2+s^2) := by
    linarith only [small,mul_lt_mul_of_pos_left r2 (pow_pos hw.1 2)]
  have a := (div_le_iff₀ pr).mp (sub_nonpos.mp kr)
  have b := (le_div_iff₀ ps).mp (sub_nonneg.mp ks)
  unfold probeDen at a b
  linarith only [a,b,mul_pos (h_pos_inside hw) (mul_pos (probe_sq_cross hr hrs) d)]

theorem ProbePair.ratio (q : ProbePair) : q.lo/q.hi ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos q.pos q.hi_in.1,(div_lt_one q.hi_in.1).mpr q.lt⟩

theorem ProbePair.lower_pos (q : ProbePair) : 0 < q.lower := by
  have v := h_probe_quadratic q.hi_in q.ratio
  rw [mul_div_cancel₀ _ q.hi_in.1.ne',div_pow,← mul_div_assoc] at v
  unfold lower
  linarith only [(lt_div_iff₀ (pow_pos q.hi_in.1 2)).mp v]

theorem ProbePair.coeff_order (q : ProbePair) (small : 2*q.hi^2 ≤ 1) :
    h q.hi * q.lo^4 < h q.lo * q.hi^4 := by
  have v := h_probe_quartic q.hi_in small q.ratio
  rw [mul_div_cancel₀ _ q.hi_in.1.ne',div_pow,← mul_div_assoc] at v
  exact (div_lt_iff₀ (pow_pos q.hi_in.1 4)).mp v

end FormalResearch.Quantum.Erasure
