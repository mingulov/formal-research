import FormalResearch.Quantum.ProbeCurvature

/-!
# Sharp two-probe constants

The output response is bracketed by explicit multiples of x²(1−x²).
Both constants are optimal already on scalars. At the lower constant
the shifted curvature vanishes at zero; at the upper constant both
endpoint slopes vanish.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set Real

private theorem curvature_turn (f g k : ℝ → ℝ)
    (fc : Continuous f) (f0 : f 0 = 0) (f1 : f 1 = 0) (g0 : g 0 = 0) (g1 : 0 ≤ g 1)
    (fg : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (gk : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (k t) t)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (fx : 0 ≤ f x) :
    ∃ r s t : ℝ, 0 < r ∧ r < s ∧ s < t ∧ t < 1 ∧ 0 ≤ k r ∧ k s ≤ 0 ∧ 0 ≤ k t := by
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope f g hx.1 fc.continuousOn
    (fun z hz => fg z ⟨hz.1.le,(hz.2.trans hx.2).le⟩)
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope f g hx.2 fc.continuousOn
    (fun z hz => fg z ⟨(hx.1.trans hz.1).le,hz.2.le⟩)
  have ga : 0 ≤ g a := by
    rw [ea,f0,sub_zero,sub_zero]
    exact div_nonneg fx hx.1.le
  have gb : g b ≤ 0 := by
    rw [eb,f1]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr fx) (sub_nonneg.mpr hx.2.le)
  have ha1 := ha.2.trans hx.2
  obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope g k ha.1
    (fun z hz => (gk z ⟨hz.1,(hz.2.trans_lt ha1).le⟩).continuousAt.continuousWithinAt)
    (fun z hz => gk z ⟨hz.1.le,(hz.2.trans ha1).le⟩)
  have hab := ha.2.trans hb.1
  obtain ⟨s,hs,es⟩ := exists_hasDerivAt_eq_slope g k hab
    (fun z hz => (gk z ⟨ha.1.le.trans hz.1,hz.2.trans hb.2.le⟩).continuousAt.continuousWithinAt)
    (fun z hz => gk z ⟨ha.1.le.trans hz.1.le,hz.2.le.trans hb.2.le⟩)
  have hb0 := hx.1.trans hb.1
  obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope g k hb.2
    (fun z hz => (gk z ⟨hb0.le.trans hz.1,hz.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => gk z ⟨hb0.le.trans hz.1.le,hz.2.le⟩)
  refine ⟨r,s,t,hr.1,hr.2.trans hs.1,hs.2.trans ht.1,ht.2,?_,?_,?_⟩
  · rw [er,g0,sub_zero,sub_zero]
    exact div_nonneg ga ha.1.le
  · rw [es]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (gb.trans ga)) (sub_nonneg.mpr hab.le)
  · rw [et]
    exact div_nonneg (sub_nonneg.mpr (gb.trans g1)) (sub_nonneg.mpr hb.2.le)

theorem ProbePair.accel_zero (q : ProbePair) (c : ℝ) :
    q.accel c 0 = 2*(q.lower-c) := by
  simp only [accel,frac,probeDen,lower]
  ring

theorem ProbePair.velocity_one (q : ProbePair) (c : ℝ) :
    q.velocity c 1 = 2*(c-q.upper) := by
  simp only [velocity,upper,mul_one]
  ring

theorem ProbePair.lower_strict (q : ProbePair) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    q.lower * defect x < q.response x := by
  by_contra! h
  obtain ⟨f0,f1,g0⟩ := q.ends q.lower
  obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing _ _ _ (q.shift_cont q.lower)
    f0 f1 g0 (fun _ hz => (q.derivs _ (Ioo_subset_Icc_self hz)).1)
    (fun _ hz => (q.derivs _ (Ico_subset_Icc_self hz)).2) hx (sub_nonpos.mpr h)
  have r' : r ∈ Icc (0:ℝ) 1 := ⟨hr.le,(hrs.trans hs).le⟩
  have s' : s ∈ Icc (0:ℝ) 1 := ⟨(hr.trans hrs).le,hs.le⟩
  obtain ⟨G,anti,e⟩ := q.secant_sign q.lower_pos.le (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  simp [accel_zero] at e
  rw [e r r'.1 r'.2] at kr
  rw [e s s'.1 s'.2] at ks
  exact (anti r r' s s' hrs (nonpos_of_mul_nonpos_right kr (pow_pos hr 2))).not_ge
    (nonneg_of_mul_nonneg_right ks (pow_pos (hr.trans hrs) 2))

theorem ProbePair.upper_for (q : ProbePair) {d : ℝ} (hd : 0 ≤ d) (hu : q.upper ≤ d) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    q.response x < d * defect x := by
  by_contra! h
  obtain ⟨f0,f1,g0⟩ := q.ends d
  have g1 : 0 ≤ q.velocity d 1 := by rw [velocity_one]; linarith
  obtain ⟨r,s,t,hr,hrs,hst,ht,kr,ks,kt⟩ := curvature_turn _ _ _ (q.shift_cont d)
    f0 f1 g0 g1 (fun _ hz => (q.derivs _ hz).1) (fun _ hz => (q.derivs _ hz).2)
    hx (sub_nonneg.mpr h)
  have r' : r ∈ Icc (0:ℝ) 1 := ⟨hr.le,(hrs.trans (hst.trans ht)).le⟩
  have s' : s ∈ Icc (0:ℝ) 1 := ⟨(hr.trans hrs).le,(hst.trans ht).le⟩
  have t' : t ∈ Icc (0:ℝ) 1 := ⟨((hr.trans hrs).trans hst).le,ht.le⟩
  obtain ⟨G,anti,e⟩ := q.secant_sign hd s'
  have a := sub_nonneg.mpr (ks.trans kr)
  have b := sub_nonneg.mpr (ks.trans kt)
  rw [e r r'] at a
  rw [e t t'] at b
  have c := nonpos_of_mul_nonneg_right a
    (sub_neg.mpr ((sq_lt_sq₀ r'.1 s'.1).mpr hrs))
  have d := nonneg_of_mul_nonneg_right b (probe_sq_cross (hr.trans hrs) hst)
  exact (anti r r' t t' (hrs.trans hst) c).not_ge d

theorem ProbePair.lower_lt_upper (q : ProbePair) : q.lower < q.upper := by
  by_contra! h
  have x : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  exact (q.lower_strict x).not_ge (q.upper_for q.lower_pos.le h x).le

theorem ProbePair.upper_pos (q : ProbePair) : 0 < q.upper :=
  q.lower_pos.trans q.lower_lt_upper

theorem ProbePair.upper_strict (q : ProbePair) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    q.response x < q.upper * defect x :=
  q.upper_for q.upper_pos.le le_rfl hx

theorem ProbePair.bounds (q : ProbePair) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    q.lower * defect x ≤ q.response x ∧ q.response x ≤ q.upper * defect x := by
  have e : q.response x = q.response |x| := by
    unfold response
    rw [← h_abs (q.lo*x),← h_abs (q.hi*x),abs_mul,abs_mul,
      abs_of_pos q.pos,abs_of_pos q.hi_in.1]
  rw [e,show defect x = defect |x| by simp [defect]]
  rcases (abs_nonneg x).eq_or_lt with a|a
  · simp [← a,response,h_zero,defect]
  rcases (abs_le.mpr hx).eq_or_lt with b|b
  · simp [b,response,defect,mul_comm]
  exact ⟨(q.lower_strict ⟨a,b⟩).le,(q.upper_strict ⟨a,b⟩).le⟩


/-- The lower constant cannot be increased, even for one scalar bias. -/
theorem ProbePair.lower_optimal (q : ProbePair) (c : ℝ) :
    (∀ x ∈ Icc (-1:ℝ) 1, c * defect x ≤ q.response x) ↔ c ≤ q.lower := by
  constructor
  · intro hm
    by_contra! h
    have hc : ContinuousAt (q.accel c) 0 := by
      unfold accel frac probeDen
      fun_prop (disch := simp)
    have h0 : q.accel c 0 < 0 := by rw [accel_zero]; linarith
    obtain ⟨ε,hε,u⟩ := Metric.eventually_nhds_iff.mp
      (hc.eventually_lt continuousAt_const h0)
    obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hε zero_lt_one)
    obtain ⟨xε,x1⟩ := lt_min_iff.mp hx'
    have hfx : 0 ≤ q.shift c x := sub_nonneg.mpr (hm _ ⟨by linarith,x1.le⟩)
    obtain ⟨f0,_,g0⟩ := q.ends c
    obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope (q.shift c) (q.velocity c) hx
      (q.shift_cont c).continuousOn
      (fun z hz => (q.derivs c ⟨hz.1.le,(hz.2.trans x1).le⟩).1)
    have ga : 0 ≤ q.velocity c a := by
      rw [ea,f0,sub_zero,sub_zero]
      exact div_nonneg hfx hx.le
    have a1 := ha.2.trans x1
    obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope (q.velocity c) (q.accel c) ha.1
      (fun z hz => (q.derivs c ⟨hz.1,hz.2.trans a1.le⟩).2.continuousAt.continuousWithinAt)
      (fun z hz => (q.derivs c ⟨hz.1.le,(hz.2.trans a1).le⟩).2)
    have kr : 0 ≤ q.accel c r := by
      rw [er,g0,sub_zero,sub_zero]
      exact div_nonneg ga ha.1.le
    apply kr.not_gt
    apply u
    rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact hr.2.trans (ha.2.trans xε)
  · exact fun h x hx =>
      (mul_le_mul_of_nonneg_right h (defect_nonneg hx)).trans (q.bounds hx).1

/-- The upper constant cannot be decreased, even for one scalar bias. -/
theorem ProbePair.upper_optimal (q : ProbePair) (c : ℝ) :
    (∀ x ∈ Icc (-1:ℝ) 1, q.response x ≤ c * defect x) ↔ q.upper ≤ c := by
  constructor
  · intro hm
    by_contra! h
    have hc := (q.derivs c (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).2.continuousAt
    have h0 : q.velocity c 1 < 0 := by rw [velocity_one]; linarith
    obtain ⟨ε,hε,u⟩ := Metric.eventually_nhds_iff.mp
      (hc.eventually_lt continuousAt_const h0)
    obtain ⟨x,hx,x1⟩ := exists_between
      (max_lt (show 1-ε < 1 by linarith) zero_lt_one)
    obtain ⟨xε,x0⟩ := max_lt_iff.mp hx
    have hfx : q.shift c x ≤ 0 := sub_nonpos.mpr (hm _ ⟨by linarith,x1.le⟩)
    obtain ⟨_,f1,_⟩ := q.ends c
    obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope (q.shift c) (q.velocity c) x1
      (q.shift_cont c).continuousOn
      (fun z hz => (q.derivs c ⟨(x0.trans hz.1).le,hz.2.le⟩).1)
    have ga : 0 ≤ q.velocity c a := by
      rw [ea,f1]
      exact div_nonneg (sub_nonneg.mpr hfx) (sub_nonneg.mpr x1.le)
    apply ga.not_gt
    apply u
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ha.2)]
    linarith [ha.1]
  · exact fun h x hx =>
      (q.bounds hx).2.trans (mul_le_mul_of_nonneg_right h (defect_nonneg hx))

end FormalResearch.Quantum.Erasure
