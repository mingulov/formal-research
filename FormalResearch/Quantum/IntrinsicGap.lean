import FormalResearch.Quantum.QuantitativeErasure

/-!
# An intrinsic formula for the averaged moment gap

The pointwise second and fourth moments do not depend on frame choices.
The second is the unshifted response; the fourth is recovered by the
centered second difference of the same response. Both can thus be
written using continuous matrix operations, including at the endpoints
of the interpolation interval.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def momentTest (a x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i*(x i)^2 / (1-(t*x i)^2)

private theorem test_cont (a x : ι → ℝ) : ContinuousAt (momentTest a x) 0 := by
  unfold momentTest
  fun_prop (disch := simp)

private theorem test_identity (a x : ι → ℝ) (hx : ∀ i, x i ∈ Icc (-1:ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    2*t^2 * momentTest a x t =
      (∑ i, a i / (1+t*x i)) + (∑ i, a i / (1+(-t)*x i)) - 2*∑ i, a i := by
  rw [momentTest,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have f := denom_pos (hx i) (show t ∈ Ioo (-1:ℝ) 1 by constructor <;> linarith [ht.1,ht.2])
  have g := denom_pos (hx i)
    (show -t ∈ Ioo (-1:ℝ) 1 by constructor <;> linarith [ht.1,ht.2])
  have d : 1-(t*x i)^2 = (1+t*x i)*(1+(-t)*x i) := by ring
  rw [d]
  rw [neg_mul,← sub_eq_add_neg] at g ⊢
  field_simp
  ring

theorem second_moment_unique (a x : ι → ℝ) (b y : κ → ℝ)
    (hx : ∀ i, x i ∈ Icc (-1:ℝ) 1) (hy : ∀ j, y j ∈ Icc (-1:ℝ) 1)
    (e : ∀ t ∈ Ioo (-1:ℝ) 1,
      (∑ i, a i / (1+t*x i)) = ∑ j, b j / (1+t*y j)) :
    (∑ i, a i*(x i)^2) = ∑ j, b j*(y j)^2 := by
  have v : momentTest a x 0 = momentTest b y 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((test_cont a x).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
      ((test_cont b y).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    apply mul_left_cancel₀ (show 2*t^2 ≠ 0 from (mul_pos (by norm_num) (pow_pos ht.1 _)).ne')
    have z := e 0 (by constructor <;> norm_num)
    simp only [zero_mul,add_zero,div_one] at z
    rw [test_identity a x hx ht,test_identity b y hy ht,
      e t (by constructor <;> linarith [ht.1,ht.2]),
      e (-t) (by constructor <;> linarith [ht.1,ht.2]),z]
  simpa [momentTest] using v

variable [DecidableEq ι] {M D : Sq ι} {u : ℝ}

def scoreVector (M D : Sq ι) (u : ℝ) :=
  (pencilOf u M)⁻¹ *ᵥ vec D

def nextVector (M D : Sq ι) (u : ℝ) :=
  pencilOf u D *ᵥ scoreVector M D u

def pencilGap (M D : Sq ι) (u : ℝ) :=
  metricAt u M D - inverseForm (pencilOf u M) (nextVector M D u)

theorem PointLaw.gap (p : PointLaw u M D) (hu : u ∈ Icc (0:ℝ) 1)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef) :
    (∑ i, p.p i * defect (p.x i)) = pencilGap M D u := by
  have hq : (pencilOf u M).PosDef := pencil_pos hu hm hm
  obtain ⟨a,b⟩ := pencilOf_bd hu hp hn
  have hd : (pencilOf u D).IsHermitian := by
    have eq := a.isHermitian.eq
    rw [conjTranspose_add,hq.isHermitian.eq] at eq
    exact add_left_cancel eq
  obtain ⟨w⟩ := whitening_exists hq hd
  let f := w.frame
  have bound : ∀ i, f.b i ∈ Icc (-1:ℝ) 1 := w.weak_bound a b
  have eq (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      (∑ i, (p.x i)^2 * p.p i / (1+t*p.x i)) = ∑ j, f.mass (vec D) j / (1+t*f.b j) := by
    rw [← p.contrast t ht,← f.resolvent_law hq bound ht]
    exact congrArg (fun A => inverseForm A (vec D)) (pencilOf_tilt u t M D)
  have e := second_moment_unique (fun i => (p.x i)^2 * p.p i) p.x
    (f.mass (vec D)) f.b p.range bound eq
  have sol : pencilOf u M *ᵥ scoreVector M D u = vec D := inv_solve hq _
  have first := p.contrast 0 (by constructor <;> norm_num)
  simp only [zero_smul,add_zero,zero_mul,div_one] at first
  have second : inverseForm (pencilOf u M) (nextVector M D u) =
      ∑ i, ((p.x i)^2 * p.p i)*(p.x i)^2 := by
    rw [← f.mass_sum,e]
    apply Finset.sum_congr rfl
    intro i _
    rw [nextVector,f.mass_square hq,sol,mul_comm]
  rw [pencilGap,first,second,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold defect
  ring


def refinedVector (M D : Sq ι) (u : ℝ) :=
  (pencilOf u M)⁻¹ *ᵥ nextVector M D u

omit [DecidableEq ι] in
theorem mul_vec_cont_on {s : Set ℝ} {a : ℝ → Sq ι} {b : ℝ → ι → ℂ}
    (ca : ContinuousOn a s) (cb : ContinuousOn b s) :
    ContinuousOn (fun u => a u *ᵥ b u) s := by
  have h : Continuous (fun t : Sq ι × (ι → ℂ) => t.1 *ᵥ t.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact h.comp_continuousOn (ca.prodMk cb)

theorem inv_pencil_cont (hm : M.PosDef) :
    ContinuousOn (fun u => (pencilOf u M)⁻¹) (Icc (0:ℝ) 1) :=
  inverse_cont (pencil_cont continuous_id' continuous_const continuous_const)
    (fun _ hu => pencil_pos hu hm hm)

theorem scoreVector_cont (hm : M.PosDef) (D : Sq ι) :
    ContinuousOn (scoreVector M D) (Icc (0:ℝ) 1) :=
  mul_vec_cont_on (inv_pencil_cont hm) continuousOn_const

theorem nextVector_cont (hm : M.PosDef) (D : Sq ι) :
    ContinuousOn (nextVector M D) (Icc (0:ℝ) 1) :=
  mul_vec_cont_on (pencil_cont continuous_id' continuous_const continuous_const).continuousOn
    (scoreVector_cont hm D)

theorem refinedVector_cont (hm : M.PosDef) (D : Sq ι) :
    ContinuousOn (refinedVector M D) (Icc (0:ℝ) 1) :=
  mul_vec_cont_on (inv_pencil_cont hm) (nextVector_cont hm D)

theorem pencilGap_cont (hm : M.PosDef) (D : Sq ι) :
    ContinuousOn (pencilGap M D) (Icc (0:ℝ) 1) := by
  have h : Continuous (fun t : (ι × ι → ℂ) × (ι × ι → ℂ) => (star t.1 ⬝ᵥ t.2).re) :=
    Complex.continuous_re.comp (continuous_fst.star.dotProduct continuous_snd)
  have hc := h.comp_continuousOn
    ((nextVector_cont hm D).prodMk (refinedVector_cont hm D))
  change ContinuousOn (fun u => (star (nextVector M D u) ⬝ᵥ refinedVector M D u).re)
    (Icc (0:ℝ) 1) at hc
  have v := (metricAt_cont hm D).sub hc
  exact v

theorem UniformAvg.gap_integral (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef) :
    m.momentGap p = ∫ u in (0:ℝ)..1, pencilGap M D u := by
  change m.L (push p defect) = _
  rw [← m.agree _ (pencilGap_cont hm D)]
  apply m.toAvg.congr
  intro u hu
  rw [push_apply p _ hu,(p u hu).gap hu hm hp hn]

theorem UniformAvg.gap_vanish (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (eq : m.momentGap p = 0) (hu : u ∈ Icc (0:ℝ) 1) :
    pencilGap M D u = 0 := by
  have nn (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : 0 ≤ pencilGap M D v := by
    rw [← (p v hv).gap hv hm hp hn]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg ((p v hv).nonneg i) (defect_nonneg ((p v hv).range i))
  refine le_antisymm ?_ (nn u hu)
  by_contra! h
  have e := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _ => 0) zero_lt_one continuousOn_const (pencilGap_cont hm D)
    (fun v hv => nn v (Ioc_subset_Icc_self hv)) ⟨u,hu,h⟩
  rw [← m.gap_integral p hm hp hn,eq] at e
  simp at e

end FormalResearch.Quantum.Erasure
