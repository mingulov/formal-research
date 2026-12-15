import FormalResearch.Quantum.OneNoiseKernel

/-!
# Minimality of the one-noise denominator

A proposed bound on all interior biases first forces a second-derivative
inequality at zero. Letting the opposite bias approach one then recovers
one term of the maximum, since the slope of h diverges there. Swapping
the sources recovers the other term. No attainment claim is needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Real Set

private theorem curvature_nonneg (f g k : ℝ → ℝ)
    (fc : Continuous f) (f0 : f 0 = 0) (g0 : g 0 = 0) (kc : ContinuousAt k 0)
    (fg : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (g t) t)
    (gk : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt g (k t) t)
    (fnn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ f x) : 0 ≤ k 0 := by
  by_contra! h
  obtain ⟨ε,hε,u⟩ := Metric.eventually_nhds_iff.mp
    (kc.eventually_lt continuousAt_const h)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hε zero_lt_one)
  obtain ⟨xε,x1⟩ := lt_min_iff.mp hx'
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope f g hx fc.continuousOn
    (fun z hz => fg z ⟨hz.1,hz.2.trans x1⟩)
  have ga : 0 ≤ g a := by
    rw [ea,f0,sub_zero,sub_zero]
    exact div_nonneg (fnn _ ⟨hx,x1⟩) hx.le
  have a1 := ha.2.trans x1
  obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope g k ha.1
    (fun z hz => (gk z ⟨hz.1,hz.2.trans_lt a1⟩).continuousAt.continuousWithinAt)
    (fun z hz => gk z ⟨hz.1.le,hz.2.trans a1⟩)
  have kr : 0 ≤ k r := by
    rw [er,g0,sub_zero,sub_zero]
    exact div_nonneg ga ha.1.le
  apply kr.not_gt
  apply u
  rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]
  exact hr.2.trans (ha.2.trans xε)

theorem kernel_at_zero {t y a c : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (b : ∀ x ∈ Ioo (0:ℝ) 1, kernel t x * a ≤ c * kernel x y) :
    envelope t * a ≤ c * envelope y := by
  let f (z : ℝ) := c * kernel y z - kernel t z * a
  let g (z : ℝ) := c * kernelD y z - kernelD t z * a
  let k (z : ℝ) := c * kernelDD y z - kernelDD t z * a
  have fc : Continuous f := (continuous_const.mul (kernel_cont y)).sub
    ((kernel_cont t).mul continuous_const)
  have f0 : f 0 = 0 := by simp [f,kernel_zero]
  have g0 : g 0 = 0 := by simp [g,kernelD,dh]
  have kc : ContinuousAt k 0 := by
    unfold k kernelDD probeDen
    fun_prop (disch := simp)
  have fg (z) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g z) z :=
    ((kernel_derivs hy ⟨hz.1.le,hz.2⟩).1.const_mul _).sub
      ((kernel_derivs ht ⟨hz.1.le,hz.2⟩).1.mul_const _)
  have gk (z) (hz : z ∈ Ico (0:ℝ) 1) : HasDerivAt g (k z) z :=
    ((kernel_derivs hy hz).2.const_mul _).sub ((kernel_derivs ht hz).2.mul_const _)
  have nn (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : 0 ≤ f x := by
    unfold f
    rw [kernel_comm y x]
    exact sub_nonneg.mpr (b x hx)
  have d := curvature_nonneg f g k fc f0 g0 kc fg gk nn
  simpa [k,kernelDD,probeDen,envelope] using d

theorem dh_large (a : ℝ) : ∃ z ∈ Ioo (0:ℝ) 1, ∀ x ∈ Ioo z 1, a < dh x := by
  obtain ⟨z,hz,hz'⟩ := exists_between
    (max_lt zero_lt_one (show 1-exp (-(2*a)) < 1 by linarith [Real.exp_pos (-(2*a))]))
  obtain ⟨z0,h⟩ := max_lt_iff.mp hz
  refine ⟨z,⟨z0,hz'⟩,fun x hx => ?_⟩
  have d := Real.log_lt_log (sub_pos.mpr hx.2)
    (show 1-x < exp (-(2*a)) by linarith [hx.1])
  rw [Real.log_exp] at d
  unfold dh
  linarith [Real.log_pos (show 1 < 1+x by linarith [hx.1])]

theorem kernel_at_one {u a c : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (ha : 0 < a)
    (b : ∀ y ∈ Ioo (0:ℝ) 1, a * kernel u y ≤ c * envelope y) :
    a * h u ≤ c := by
  by_contra! viol
  have hc : 0 < c := by
    have e : 0 < kernel u u := sub_pos.mpr (h_strict hu hu)
    exact pos_of_mul_pos_left ((mul_pos ha e).trans_le (b _ hu)) (envelope_pos hu).le
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  let f (z : ℝ) := c * envelope z - a * kernel u z
  let g (z : ℝ) := c * (log 2*(2*z) - dh z) - a * kernelD u z
  have fc : Continuous f := (continuous_const.mul
    ((continuous_const.mul (continuous_id'.pow 2)).sub h_cont)).sub
      (continuous_const.mul (kernel_cont u))
  have f1 : f 1 = 0 := by simp [f,kernel_one,envelope,h_one]
  have fg (z) (hz : z ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g z) z := by
    have d : HasDerivAt envelope (log 2*(2*z) - dh z) z := by
      convert! ((hasDerivAt_pow 2 z).const_mul (log 2)).sub
        (h_deriv (show z ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hz.1],hz.2⟩)) using 1
      norm_num
    exact (d.const_mul c).sub ((kernel_derivs hu ⟨hz.1.le,hz.2⟩).1.const_mul a)
  obtain ⟨x,hx,big⟩ := dh_large (a * log 2 * u * dh u / (a*h u-c))
  obtain ⟨z,hz,ez⟩ := exists_hasDerivAt_eq_slope f g hx.2 fc.continuousOn
    (fun w hw => fg w ⟨hx.1.trans hw.1,hw.2⟩)
  have gz : g z ≤ 0 := by
    rw [ez,f1,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (b x hx)))
      (sub_nonneg.mpr hx.2.le)
  have z0 := hx.1.trans hz.1
  have v := (div_lt_iff₀ (sub_pos.mpr viol)).mp (big z hz)
  have le : dh (u*z) ≤ dh u := by
    have e := mul_le_of_le_one_right hu.1.le hz.2.le
    have m := mul_pos hu.1 z0
    unfold dh
    linarith only [Real.log_le_log (show 0 < 1+u*z by linarith) (add_le_add_right e 1),
      Real.log_le_log (sub_pos.mpr hu.2) (sub_le_sub_left e 1)]
  unfold g kernelD at gz
  linarith only [gz,v,mul_pos (mul_pos hc p) z0,
    mul_le_mul_of_nonneg_left le (mul_pos (mul_pos ha p) hu.1).le]

/-- Sharp denominator even when the comparison is tested only on
strictly interior scalar biases. This also characterizes the best
denominator for the corresponding upper bound on the full square. -/
theorem kernel_optimal {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) (c : ℝ) :
    (∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      kernel t x * kernel u y ≤ c * kernel x y) ↔ probeCap t u ≤ c := by
  constructor
  · intro b
    apply max_le
    · exact kernel_at_one hu (envelope_pos ht) fun y hy =>
        kernel_at_zero ht hy fun x hx => b x hx y hy
    rw [mul_comm (h t)]
    apply kernel_at_one ht (envelope_pos hu)
    intro x hx
    apply kernel_at_zero hu hx
    intro y hy
    rw [mul_comm (kernel u y),kernel_comm y x]
    exact b x hx y hy
  intro hc x hx y hy
  refine (kernel_interior ht hu hx hy).trans (mul_le_mul_of_nonneg_right hc ?_)
  exact (sub_pos.mpr (h_strict hx hy)).le

end FormalResearch.Quantum.Erasure
