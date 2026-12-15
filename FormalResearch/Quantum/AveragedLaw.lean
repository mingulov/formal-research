import FormalResearch.Quantum.MatrixCalculus

/-!
# One averaged spectral law and the integrated resolvent inequality

The choice of point law for each u is fixed before any shift, sign or
second system is chosen. Only bounded functions are used in comparisons.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D : Sq ι} {A B : Sq κ}

abbrev Laws (M D : Sq ι) := ∀ u : ℝ, u ∈ Icc (0:ℝ) 1 → PointLaw u M D

def push (p : Laws M D) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := fun f u => if hu : u ∈ Icc (0:ℝ) 1 then
    ∑ i, (p u hu).p i * f ((p u hu).x i) else 0
  map_add' := by
    intro f g
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp only [dif_pos hu,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    · simp only [dif_neg hu,Pi.add_apply,add_zero]
  map_smul' := by
    intro r f
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp only [dif_pos hu,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp only [dif_neg hu,Pi.smul_apply,smul_zero]

theorem push_apply (p : Laws M D) (f : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    push p f u = ∑ i, (p u hu).p i * f ((p u hu).x i) := by
  change (if h : u ∈ Icc (0:ℝ) 1 then
    ∑ i, (p u h).p i * f ((p u h).x i) else 0) = _
  rw [dif_pos hu]

def UniformAvg.law (m : UniformAvg) (p : Laws M D) : Avg (-1) where
  L := m.L.comp (push p)
  const := by
    intro c
    change m.L (push p (fun _ => c)) = c
    refine Eq.trans (m.toAvg.congr (g:=fun _ => c) ?_) (m.const c)
    intro u hu
    rw [push_apply p _ hu,← Finset.sum_mul,(p u hu).prob,one_mul]
  pos := by
    intro f b hb
    change 0 ≤ m.L (push p f)
    apply m.pos _ b
    intro u hu
    rw [push_apply p _ hu]
    constructor
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg ((p u hu).nonneg i) (hb _ ((p u hu).range i)).1
    · calc
        _ ≤ ∑ i, (p u hu).p i * b := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hb _ ((p u hu).range i)).2 ((p u hu).nonneg i)
        _ = b := by rw [← Finset.sum_mul,(p u hu).prob,one_mul]

theorem UniformAvg.law_contrast (m : UniformAvg) (p : Laws M D)
    {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    m.metric (M+t • D) D = (m.law p).L (fun x => x^2/(1+t*x)) := by
  apply m.toAvg.congr (g:=push p (fun x => x^2/(1+t*x)))
  intro u hu
  rw [push_apply p _ hu,(p u hu).contrast _ ht]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_div_assoc,mul_comm ((p u hu).p i)]

omit [Fintype κ] [DecidableEq κ] in
theorem tilt_closed (ha : A.PosDef) (hp : (A+B).PosDef) (hn : (A-B).PosDef)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : (A+x • B).PosDef := by
  rcases hx.1.eq_or_lt with h|h
  · subst x
    simpa [sub_eq_add_neg] using hn
  rcases hx.2.eq_or_lt with v|v
  · subst x
    simpa using hp
  exact tilted_pos ha hp.posSemidef hn.posSemidef ⟨h,v⟩

omit [Fintype κ] [DecidableEq κ] in
theorem tilt_semidef (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : (A+x • B).PosSemidef := by
  have eq : A+x • B = ((1+x)/2) • (A+B) + ((1-x)/2) • (A-B) := by
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,Complex.real_smul,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sub,Complex.ofReal_div,
      Complex.ofReal_ofNat]
    ring
  rw [eq]
  exact (hp.smul (by linarith [hx.1] : 0 ≤ (1+x)/2)).add
    (hn.smul (by linarith [hx.2] : 0 ≤ (1-x)/2))

theorem inverse_trace_nonneg (ha : A.PosDef) : 0 ≤ (A⁻¹).trace.re :=
  (Complex.nonneg_iff.mp ha.inv.posSemidef.trace_nonneg).1

/-- Integrated (3), with a single law usable for every second factor.
The right-hand side is positive, so the difference on which positivity
of the extension is invoked is bounded by the continuous metric. -/
theorem UniformAvg.shift_comparison (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : A.PosDef) (hb : (A+B).PosDef) (hc : (A-B).PosDef) :
    (m.law p).L (fun x => ((A+x • B)⁻¹).trace.re) ≤
      m.metric (joint M D A B) (M ⊗ₖ (1 : Sq κ)) := by
  let f (u : ℝ) := metricAt u (joint M D A B) (M ⊗ₖ (1 : Sq κ))
  let g := push p (fun x => ((A+x • B)⁻¹).trace.re)
  have pd := ((p 0 ⟨le_rfl,zero_le_one⟩).compare ⟨le_rfl,zero_le_one⟩ hm hp hn ha hb hc).1
  have cont : ContinuousOn f (Icc (0:ℝ) 1) := metricAt_cont pd _
  obtain ⟨b,hbnd⟩ := (isCompact_Icc.image_of_continuousOn cont).bddAbove
  change m.L g ≤ m.L f
  rw [← sub_nonneg,← map_sub]
  apply m.pos _ b
  intro u hu
  have eg : g u = ∑ i, (p u hu).p i * ((A+(p u hu).x i • B)⁻¹).trace.re :=
    push_apply p _ hu
  have low : 0 ≤ g u := by
    rw [eg]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((p u hu).nonneg i)
      (inverse_trace_nonneg (tilt_closed ha hb hc ((p u hu).range i)))
  have high : g u ≤ f u := eg.le.trans ((p u hu).compare hu hm hp hn ha hb hc).2
  exact ⟨sub_nonneg.mpr high,(sub_le_self (f u) low).trans (hbnd ⟨u,hu,rfl⟩)⟩

theorem UniformAvg.metric_identity (m : UniformAvg) (ha : A.PosDef) :
    m.metric A 1 = (A⁻¹).trace.re := by
  refine Eq.trans (m.toAvg.congr (g:=fun _ => (A⁻¹).trace.re) ?_) (m.const _)
  intro u hu
  exact FormalResearch.Quantum.Erasure.metric_identity hu ha

theorem UniformAvg.metric_unperturbed (m : UniformAvg) (hm : M.PosDef)
    (tr : M.trace = 1) (ha : A.PosDef) :
    m.metric (M ⊗ₖ A) (M ⊗ₖ (1 : Sq κ)) = (A⁻¹).trace.re := by
  refine Eq.trans (m.toAvg.congr (g:=fun _ => (A⁻¹).trace.re) ?_) (m.const _)
  intro u hu
  exact FormalResearch.Quantum.Erasure.metric_unperturbed hu hm tr ha

end FormalResearch.Quantum.Erasure
