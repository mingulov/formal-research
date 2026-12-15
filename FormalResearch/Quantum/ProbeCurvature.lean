import FormalResearch.Quantum.ProbeParameters

/-!
# Curvature of the two-probe entropy response

Subtracting c x²(1−x²) shifts the curvature by an affine function of
x². For c ≥ 0, with one endpoint fixed, once a secant slope in x²
is nonpositive, every subsequent one is strictly negative. This
suffices at all interior attenuations. The old, stronger monotonicity
on the restricted interval is retained with its explicit hypothesis.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set Real

def ProbePair.frac (q : ProbePair) (a b x : ℝ) :=
  a / probeDen q.lo x - b / probeDen q.hi x

theorem ProbePair.frac_neg (q : ProbePair) {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Icc (0:ℝ) 1) : q.frac a b x < 0 := by
  have cmp : probeDen q.hi x ≤ probeDen q.lo x := by
    unfold probeDen
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right
      ((sq_lt_sq₀ q.pos.le q.hi_in.1.le).mpr q.lt).le (sq_nonneg _)) _
  exact sub_neg.mpr ((div_le_div_of_nonneg_left ha.le (probeDen_pos q.hi_in hx) cmp).trans_lt
    (div_lt_div_of_pos_right hab (probeDen_pos q.hi_in hx)))

private theorem delta_frac {w x y : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (a : ℝ) :
    a / probeDen w y - a / probeDen w x =
      (y^2-x^2)*(a*w^2 / probeDen w x / probeDen w y) := by
  have e (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (d : u-v = w^2*(y^2-x^2)) :
      a/v-a/u = (y^2-x^2)*(a*w^2/u/v) := by
    field_simp
    linarith only [congrArg (fun z => a*z) d]
  exact e _ _ (probeDen_pos hw hx) (probeDen_pos hw hy) (by unfold probeDen; ring)

theorem ProbePair.frac_delta (q : ProbePair) (a b : ℝ) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    q.frac a b y - q.frac a b x = (y^2-x^2) *
      q.frac (a*q.lo^2/probeDen q.lo x) (b*q.hi^2/probeDen q.hi x) y := by
  unfold frac
  linarith only [delta_frac q.lo_in hx hy a,delta_frac q.hi_in hx hy b]

theorem ProbePair.frac_decreases (q : ProbePair) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictAntiOn (q.frac a b) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  have d : 0 < y^2 - x^2 := sub_pos.mpr ((sq_lt_sq₀ hx.1 hy.1).mpr hxy)
  have e : a*q.lo^2 < b*q.hi^2 :=
    (mul_lt_mul_of_pos_right hab (pow_pos q.pos 2)).trans
      (mul_lt_mul_of_pos_left ((sq_lt_sq₀ q.pos.le q.hi_in.1.le).mpr q.lt) (ha.trans hab))
  have p := mul_pos ha (pow_pos q.pos 2)
  have g : a*q.lo^2/probeDen q.lo x < b*q.hi^2/probeDen q.hi x :=
    sub_neg.mp (q.frac_neg p e hx)
  rw [← sub_neg,q.frac_delta a b hx hy]
  exact mul_neg_of_pos_of_neg d (q.frac_neg (div_pos p (probeDen_pos q.lo_in hx)) g hy)

def ProbePair.shift (q : ProbePair) (c x : ℝ) := q.response x - c*defect x
def ProbePair.velocity (q : ProbePair) (c x : ℝ) :=
  h q.hi * (dh (q.lo*x)*q.lo) - h q.lo * (dh (q.hi*x)*q.hi) - c*(2*x-4*x^3)
def ProbePair.accel (q : ProbePair) (c x : ℝ) :=
  q.frac (h q.hi*q.lo^2) (h q.lo*q.hi^2) x - c*(2-12*x^2)

theorem ProbePair.response_cont (q : ProbePair) : Continuous q.response :=
  (continuous_const.mul (h_cont.comp (continuous_const.mul continuous_id'))).sub
    (continuous_const.mul (h_cont.comp (continuous_const.mul continuous_id')))

theorem ProbePair.shift_cont (q : ProbePair) (c : ℝ) : Continuous (q.shift c) :=
  q.response_cont.sub (continuous_const.mul defect_cont)

theorem ProbePair.ends (q : ProbePair) (c : ℝ) :
    q.shift c 0 = 0 ∧ q.shift c 1 = 0 ∧ q.velocity c 0 = 0 := by
  simp [shift,response,defect,h_zero,velocity,dh,mul_comm]

theorem ProbePair.derivs (q : ProbePair) (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt (q.shift c) (q.velocity c x) x ∧
    HasDerivAt (q.velocity c) (q.accel c x) x := by
  have d : HasDerivAt defect (2*x-4*x^3) x := by
    convert! (hasDerivAt_pow 2 x).mul ((hasDerivAt_pow 2 x).const_sub 1) using 1
    ring
  have dd : HasDerivAt (fun z => 2*z-4*z^3) (2-12*x^2) x := by
    convert! ((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 3 x).const_mul 4) using 1
    ring
  obtain ⟨a,b⟩ := probe_derivs q.lo_in hx
  obtain ⟨g,f⟩ := probe_derivs q.hi_in hx
  refine ⟨((a.const_mul (h q.hi)).sub (g.const_mul (h q.lo))).sub (d.const_mul c),?_⟩
  convert! ((b.const_mul (h q.hi)).sub (f.const_mul (h q.lo))).sub (dd.const_mul c) using 1
  unfold accel frac
  rw [mul_div_assoc,mul_div_assoc]

theorem ProbePair.secants (q : ProbePair) (small : 2*q.hi^2 ≤ 1) (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ G : ℝ → ℝ, StrictAntiOn G (Icc (0:ℝ) 1) ∧
      ∀ y ∈ Icc (0:ℝ) 1, q.accel c y - q.accel c x = (y^2-x^2) * G y := by
  let a := h q.hi*q.lo^4
  let b := h q.lo*q.hi^4
  have pos : 0 < a := mul_pos (h_pos_inside q.hi_in) (pow_pos q.pos 4)
  have cmp : a/probeDen q.lo x < b/probeDen q.hi x :=
    sub_neg.mp (q.frac_neg pos (q.coeff_order small) hx)
  refine ⟨_,(q.frac_decreases (div_pos pos (probeDen_pos q.lo_in hx)) cmp).add_const (12*c),?_⟩
  intro y hy
  have e := q.frac_delta (h q.hi*q.lo^2) (h q.lo*q.hi^2) hx hy
  rw [show h q.hi*q.lo^2*q.lo^2 = a by unfold a; ring,
    show h q.lo*q.hi^2*q.hi^2 = b by unfold b; ring] at e
  unfold accel
  linarith only [e]

/-- The negative pole dominates from the first sign change onwards. -/
theorem ProbePair.frac_falls (q : ProbePair) {a b : ℝ} (ha : 0 < a) {r s : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (hrs : r < s)
    (h : q.frac a b r ≤ 0) : q.frac a b s < q.frac a b r := by
  have cmp := sub_nonpos.mp h
  have pos := div_pos ha (probeDen_pos q.lo_in hr)
  have g : a*q.lo^2/probeDen q.lo r < b*q.hi^2/probeDen q.hi r := by
    rw [mul_div_right_comm, mul_div_right_comm b]
    exact (mul_lt_mul_of_pos_left ((sq_lt_sq₀ q.pos.le q.hi_in.1.le).mpr q.lt) pos).trans_le
      (mul_le_mul_of_nonneg_right cmp (sq_nonneg _))
  rw [← sub_neg,q.frac_delta a b hr hs]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr ((sq_lt_sq₀ hr.1 hs.1).mpr hrs))
    (q.frac_neg (div_pos (mul_pos ha (pow_pos q.pos 2)) (probeDen_pos q.lo_in hr)) g hs)

theorem ProbePair.secant_sign (q : ProbePair) {c : ℝ} (hc : 0 ≤ c)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ G : ℝ → ℝ,
      (∀ r ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, r < s → G r ≤ 0 → G s < 0) ∧
      ∀ y ∈ Icc (0:ℝ) 1, q.accel c y - q.accel c x = (y^2-x^2) * G y := by
  let a := h q.hi*q.lo^2*q.lo^2/probeDen q.lo x
  let b := h q.lo*q.hi^2*q.hi^2/probeDen q.hi x
  have pos : 0 < a := div_pos (mul_pos (mul_pos (h_pos_inside q.hi_in)
    (pow_pos q.pos 2)) (pow_pos q.pos 2)) (probeDen_pos q.lo_in hx)
  refine ⟨fun y => q.frac a b y + 12*c,?_,?_⟩
  · intro r hr s hs hrs h
    change q.frac a b r + 12*c ≤ 0 at h
    exact (add_lt_add_left (q.frac_falls pos hr hs hrs
      (show q.frac a b r ≤ 0 by linarith)) (12*c)).trans_le h
  · intro y hy
    dsimp only [accel,a,b]
    linarith only [q.frac_delta (h q.hi*q.lo^2) (h q.lo*q.hi^2) hx hy]

end FormalResearch.Quantum.Erasure
