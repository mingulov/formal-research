import FormalResearch.Quantum.MixedPencil
import FormalResearch.Quantum.UniformCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.Instances.Matrix

/-!
# Entropy Hessian, including noncommuting directions

The first derivative is squeezed between tangent slopes. The second
follows by continuity from the exact mixed-pencil identity. Positivity
is required on a compact window containing the differentiation point
in its interior, not at a singular endpoint of the whole path.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [TopologicalSpace X]

omit [Fintype ι] in
theorem pencil_cont {u : X → ℝ} {H K : X → Sq ι}
    (hu : Continuous u) (hp : Continuous H) (hq : Continuous K) :
    Continuous (fun x => pencil (u x) (H x) (K x)) := by
  have a : Continuous (fun x => (1:Sq ι) ⊗ₖ H x) :=
    continuous_matrix fun i j => continuous_const.mul (hp.matrix_elem i.2 j.2)
  have b : Continuous (fun x => (K x)ᵀ ⊗ₖ (1:Sq ι)) :=
    continuous_matrix fun i j => (hq.matrix_elem j.1 i.1).mul continuous_const
  exact ((continuous_const.sub hu).smul a).add (hu.smul b)

theorem inverse_cont {H : X → Sq ι} {s : Set X}
    (hc : Continuous H) (hp : ∀ x ∈ s, (H x).PosDef) :
    ContinuousOn (fun x => (H x)⁻¹) s := by
  intro x hx
  have hu := (Matrix.isUnit_iff_isUnit_det (H x)).mp (hp x hx).isUnit
  have hi : ContinuousAt Inv.inv (H x) := continuousAt_matrix_inv _
    (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hu.ne_zero)
  exact (hi.comp hc.continuousAt).continuousWithinAt

theorem mixed_cont (Z : Sq ι) {s : Set X} {u : X → ℝ} {H K : X → Sq ι}
    (hu : Continuous u) (hp : Continuous H) (hq : Continuous K)
    (bu : ∀ x ∈ s, u x ∈ Icc (0:ℝ) 1) (ph : ∀ x ∈ s, (H x).PosDef)
    (pk : ∀ x ∈ s, (K x).PosDef) :
    ContinuousOn (fun x => mixed (H x) (K x) Z (u x)) s := by
  have h := inverse_cont (s:=s) (pencil_cont hu hp hq)
    (fun x hx => pencil_pos (bu x hx) (ph x hx) (pk x hx))
  have g : Continuous (fun Y : Sq (ι × ι) => (star (vec Z) ⬝ᵥ Y *ᵥ vec Z).re) :=
    Complex.continuous_re.comp (continuous_const.dotProduct
      (continuous_id'.matrix_mulVec continuous_const))
  exact g.comp_continuousOn h

theorem metricAt_cont {H : Sq ι} (hp : H.PosDef) (Z : Sq ι) :
    ContinuousOn (fun u => metricAt u H Z) (Icc (0:ℝ) 1) :=
  mixed_cont Z (H:=fun _ => H) (K:=fun _ => H) continuous_id' continuous_const
    continuous_const (fun _ hx => hx) (fun _ _ => hp) (fun _ _ => hp)

open scoped Matrix.Norms.L2Operator in
theorem entropyTrace_cont {H : X → Sq ι} {s : Set X}
    (hc : Continuous H) (hp : ∀ x ∈ s, (H x).IsHermitian) :
    ContinuousOn (fun x => entropyTrace (H x)) s := by
  have v : ContinuousOn (fun x => cfc (fun r : ℝ => r*log r) (H x)) s :=
    ContinuousOn.cfc_of_mem_nhdsSet (s:=Set.univ) _ Filter.univ_mem hc.continuousOn
      (fun x hx => (hp x hx).isSelfAdjoint) Real.continuous_mul_log.continuousOn
  have t : Continuous (fun A : Sq ι => A.trace.re) :=
    Complex.continuous_re.comp continuous_id'.matrix_trace
  exact t.comp_continuousOn v

open scoped Matrix.Norms.L2Operator in
theorem gradient_cont (Z : Sq ι) {H : X → Sq ι} {s : Set X}
    (hc : Continuous H) (hp : ∀ x ∈ s, (H x).PosDef) :
    ContinuousOn (fun x => gradient (H x) Z) s := by
  have incl : (⋃ x ∈ s, spectrum ℝ (H x)) ⊆ Ioi (0 : ℝ) := by
    intro v hv
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hv
    obtain ⟨hxs,hv⟩ := Set.mem_iUnion.mp hx
    rw [(hp x hxs).isHermitian.spectrum_real_eq_range_eigenvalues] at hv
    obtain ⟨i,rfl⟩ := hv
    exact (hp x hxs).eigenvalues_pos i
  have v : ContinuousOn (fun x => cfc (fun r : ℝ => log r + 1) (H x)) s :=
    ContinuousOn.cfc_of_mem_nhdsSet (s:=Ioi (0:ℝ)) _
      (isOpen_Ioi.mem_nhdsSet.mpr incl) hc.continuousOn
      (fun x hx => (hp x hx).isHermitian.isSelfAdjoint)
      ((Real.continuousOn_log.mono (fun _ hx => ne_of_gt hx)).add continuousOn_const)
  have t : Continuous (fun A : Sq ι => (Zᴴ*A).trace.re) :=
    Complex.continuous_re.comp (continuous_const.mul continuous_id').matrix_trace
  exact t.comp_continuousOn v

theorem gradient_scale (H Z : Sq ι) (r : ℝ) :
    gradient H (r • Z) = r * gradient H Z := by
  unfold gradient
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem path_sub (A Z : Sq ι) (s t : ℝ) :
    (A+s • Z) - (A+t • Z) = (s-t) • Z := by
  rw [sub_smul]
  abel

theorem support_deriv (f g : ℝ → ℝ) {t : ℝ} (gc : ContinuousAt g t)
    (h : ∀ᶠ s in 𝓝 t, (s-t)*g t ≤ f s-f t ∧ (t-s)*g s ≤ f t-f s) :
    HasDerivAt f (g t) t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  have hs := (Metric.tendsto_nhds.mp (show Tendsto g (𝓝 t) (𝓝 (g t)) from gc) ε hε)
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,hs.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with s hst d ne
  have n : s ≠ t := ne
  rw [Real.dist_eq,abs_lt] at d
  rw [slope_def_field,Real.dist_eq,abs_lt]
  rcases lt_or_gt_of_ne n with v|v
  · have a : (f s-f t)/(s-t) ≤ g t :=
      (div_le_iff_of_neg (sub_neg.mpr v)).mpr (by linarith [hst.1])
    have b : g s ≤ (f s-f t)/(s-t) :=
      (le_div_iff_of_neg (sub_neg.mpr v)).mpr (by linarith [hst.2])
    constructor <;> linarith [d.1,d.2]
  · have a : g t ≤ (f s-f t)/(s-t) :=
      (le_div_iff₀ (sub_pos.mpr v)).mpr (by linarith [hst.1])
    have b : (f s-f t)/(s-t) ≤ g s :=
      (div_le_iff₀ (sub_pos.mpr v)).mpr (by linarith [hst.2])
    constructor <;> linarith [d.1,d.2]

variable {A Z : Sq ι} {l r t : ℝ}

/-- The Kubo–Mori quadratic form in the paper. -/
def UniformAvg.metric (m : UniformAvg) (H Z : Sq ι) : ℝ :=
  m.L (fun u => metricAt u H Z)

theorem UniformAvg.metric_cont (m : UniformAvg) {Y : Type} [MetricSpace Y] {s : Set Y}
    {H : Y → Sq ι} (hs : IsCompact s) (hc : Continuous H)
    (hp : ∀ x ∈ s, (H x).PosDef) (Z : Sq ι) :
    ContinuousOn (fun x => m.metric (H x) Z) s := by
  apply m.toAvg.continuousOn (F:=fun x u => metricAt u (H x) Z) hs
  exact mixed_cont (X:=Y × ℝ) (s:=s ×ˢ Icc (0:ℝ) 1) (u:=Prod.snd) Z
    (H:=fun p => H p.1) (K:=fun p => H p.1) continuous_snd
    (hc.comp continuous_fst) (hc.comp continuous_fst) (fun _ h => h.2)
    (fun _ h => hp _ h.1) (fun _ h => hp _ h.1)

theorem UniformAvg.gradient_deriv (m : UniformAvg)
    (hp : ∀ s ∈ Icc l r, (A+s • Z).PosDef) (ht : t ∈ Ioo l r) :
    HasDerivAt (fun s => gradient (A+s • Z) Z) (m.metric (A+t • Z) Z) t := by
  have pt := hp t ⟨ht.1.le,ht.2.le⟩
  let F (s : ℝ) := mixed (A+t • Z) (A+s • Z) Z
  have c : ContinuousOn (fun s => m.L (F s)) (Icc l r) := by
    apply m.toAvg.continuousOn (F:=F) isCompact_Icc
    exact mixed_cont (X:=ℝ × ℝ) (s:=Icc l r ×ˢ Icc (0:ℝ) 1) (u:=Prod.snd) Z
      (H:=fun _ => A+t • Z) (K:=fun p => A+p.1 • Z)
      continuous_snd continuous_const (continuous_const.add
        (continuous_fst.smul continuous_const)) (fun _ h => h.2)
      (fun _ _ => pt) (fun _ h => hp _ h.1)
  have v := c.continuousAt (Icc_mem_nhds ht.1 ht.2)
  rw [hasDerivAt_iff_tendsto_slope]
  have vv : Tendsto (fun s => m.L (F s)) (𝓝[≠] t) (𝓝 (m.L (F t))) :=
    v.tendsto.mono_left nhdsWithin_le_nhds
  apply vv.congr'
  have n : ∀ᶠ s in 𝓝[≠] t, s ∈ Icc l r :=
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  filter_upwards [n,self_mem_nhdsWithin] with s hs ne
  have sne : s ≠ t := ne
  rw [slope_def_field,m.gradient_delta pt (hp s hs) Z (path_sub A Z s t),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr sne)]

theorem UniformAvg.entropyTrace_deriv (m : UniformAvg)
    (hp : ∀ s ∈ Icc l r, (A+s • Z).PosDef) (ht : t ∈ Ioo l r) :
    HasDerivAt (fun s => entropyTrace (A+s • Z)) (gradient (A+t • Z) Z) t := by
  have p := hp t ⟨ht.1.le,ht.2.le⟩
  apply support_deriv _ (fun s => gradient (A+s • Z) Z) (m.gradient_deriv hp ht).continuousAt
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  have a := entropy_tangent p (hp s hs)
  have b := entropy_tangent (hp s hs) p
  rw [path_sub,gradient_scale] at a b
  exact ⟨a,b⟩

end FormalResearch.Quantum.Erasure
