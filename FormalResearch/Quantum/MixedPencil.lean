import FormalResearch.Quantum.SpectralCoordinates
import FormalResearch.Quantum.Averaging
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import FormalResearch.Quantum.UniformCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Topology.Instances.Matrix
import FormalResearch.Quantum.ScalarErasure
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Exact mixed-pencil divided difference

Rather than differentiating a matrix-valued logarithm, compute the
finite change of its pairing with the direction. Each scalar difference
is the integral of a derivative on the positive segment from a to b.
The expression remains exact when eigenvalues coincide or t = 0.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set MeasureTheory
open scoped MatrixOrder ComplexOrder

structure UniformAvg extends Avg 0 where
  agree : ∀ f : ℝ → ℝ, ContinuousOn f (Icc (0:ℝ) 1) →
    L f = ∫ u in (0:ℝ)..1, f u

theorem uniform_exists : Nonempty UniformAvg := by
  obtain ⟨m,hm⟩ := avg_exists
  exact ⟨m,hm⟩

theorem Avg.mul {a : ℝ} (m : Avg a) (c : ℝ) (f : ℝ → ℝ) :
    c * m.L f = m.L (fun u => c * f u) := (map_smul m.L c f).symm

def interp (a b u : ℝ) := (1-u)*a + u*b

theorem interp_pos {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < interp a b u := by
  rcases hu.2.eq_or_lt with h|h
  · subst u
    simpa [interp] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg hu.1 hb.le)

theorem UniformAvg.log_divided (m : UniformAvg) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log b - log a = m.L (fun u => (b-a)/interp a b u) := by
  have hc : ContinuousOn (fun u => (b-a)/interp a b u) (Icc (0:ℝ) 1) := by
    apply ContinuousOn.div continuousOn_const
    · unfold interp
      fun_prop
    · exact fun _ hu => (interp_pos ha hb hu).ne'
  have dh (u) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun v => log (interp a b v)) ((b-a)/interp a b u) u := by
    rw [uIcc_of_le zero_le_one] at hu
    apply HasDerivAt.log _ (interp_pos ha hb hu).ne'
    convert! (((hasDerivAt_id' u).const_sub 1).mul_const a).add
      ((hasDerivAt_id' u).mul_const b) using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt dh
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [m.agree _ hc,h]
  simp [interp]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Sq ι}

def mixed (H K Z : Sq ι) (u : ℝ) := inverseForm (pencil u H K) (vec Z)

def cell (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) (i j : ι) (u : ℝ) :=
  prodRe (coord p q Z i j) (coord p q Z i j) / interp (lam p i) (lam q j) u

theorem cell_formula (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) :
    mixed H K Z u = ∑ j, ∑ i, cell p q Z i j u := by
  obtain ⟨Y,hy⟩ := vec_bijective.surjective ((pencil u H K)⁻¹ *ᵥ vec Z)
  have e : (1-u) • (H*Y) + u • (Y*K) = Z := by
    apply vec_bijective.injective
    rw [← pencil_action,hy,inv_solve (pencil_pos hu p q)]
  have en : mixed H K Z u = (Zᴴ * Y).trace.re := by
    unfold mixed inverseForm
    rw [← hy,star_vec_dotProduct_vec]
  rw [en,coord_pair p q]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have s : (interp (lam p i) (lam q j) u : ℂ) * coord p q Y i j = coord p q Z i j := by
    have eq := congrArg (fun A => coord p q A i j) e
    dsimp only at eq
    rw [coord_add,coord_smul,coord_smul,Matrix.add_apply,Matrix.smul_apply,
      Matrix.smul_apply,Complex.real_smul,Complex.real_smul,coord_left,coord_right] at eq
    rw [← eq,interp,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,add_mul,
      mul_assoc,mul_assoc]
  unfold cell
  rw [eq_div_iff (interp_pos (lam_pos p i) (lam_pos q j) hu).ne',mul_comm,
    ← prodRe_scale,s]

theorem UniformAvg.mixed_sum (m : UniformAvg) (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) :
    m.L (mixed H K Z) = ∑ j, ∑ i, m.L (cell p q Z i j) := by
  have z : m.L (mixed H K Z) = m.L (∑ j, ∑ i, cell p q Z i j) := by
    apply m.toAvg.congr
    intro u hu
    simp only [Finset.sum_apply,cell_formula p q Z hu]
  rw [z]
  simp only [map_sum]

theorem UniformAvg.cell_gradient (m : UniformAvg) (p : H.PosDef) (q : K.PosDef) (Z : Sq ι)
    {t : ℝ} (ht : K-H = t • Z) (i j : ι) :
    prodRe (coord p q Z i j) (coord p q
      (cfc (fun x : ℝ => log x+1) K - cfc (fun x : ℝ => log x+1) H) i j) =
    t * m.L (cell p q Z i j) := by
  have shift := coord_delta p q i j
  rw [ht,coord_smul,Matrix.smul_apply,Complex.real_smul] at shift
  have w := congrArg (prodRe (coord p q Z i j)) shift
  rw [prodRe_scale,prodRe_scale] at w
  rw [coord_sub,Matrix.sub_apply,coord_cfc_right,coord_cfc_left,← sub_mul,
    ← Complex.ofReal_sub,prodRe_scale,add_sub_add_right_eq_sub,
    m.log_divided (lam_pos p i) (lam_pos q j),mul_comm (m.L _),m.toAvg.mul,m.toAvg.mul]
  apply m.toAvg.congr
  intro u _
  unfold cell
  rw [← mul_div_assoc,← mul_div_assoc,w,mul_comm (lam q j - lam p i)]

/-- Directional finite difference of the gradient of Tr(A log A).
This is an exact identity for arbitrary finite complex matrices. -/
theorem UniformAvg.gradient_delta (m : UniformAvg)
    (p : H.PosDef) (q : K.PosDef) (Z : Sq ι) {t : ℝ} (ht : K-H = t • Z) :
    gradient K Z - gradient H Z = t * m.L (mixed H K Z) := by
  unfold gradient
  rw [← Complex.sub_re,← trace_sub,← Matrix.mul_sub,coord_pair p q,m.mixed_sum p q]
  simp only [m.cell_gradient p q Z ht,Finset.mul_sum]

end FormalResearch.Quantum.Erasure

end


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
  exact mixed_cont Z (H:=fun p => H p.1) (K:=fun p => H p.1) continuous_snd
    (hc.comp continuous_fst) (hc.comp continuous_fst) (fun _ h => h.2)
    (fun _ h => hp _ h.1) (fun _ h => hp _ h.1)

theorem UniformAvg.gradient_deriv (m : UniformAvg)
    (hp : ∀ s ∈ Icc l r, (A+s • Z).PosDef) (ht : t ∈ Ioo l r) :
    HasDerivAt (fun s => gradient (A+s • Z) Z) (m.metric (A+t • Z) Z) t := by
  have pt := hp t ⟨ht.1.le,ht.2.le⟩
  let F (s : ℝ) := mixed (A+t • Z) (A+s • Z) Z
  have c : ContinuousOn (fun s => m.L (F s)) (Icc l r) := by
    apply m.toAvg.continuousOn (F:=F) isCompact_Icc
    exact mixed_cont Z (H:=fun _ => A+t • Z) (K:=fun p => A+p.1 • Z)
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
  <;> rfl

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

end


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
    · simp [hu,mul_add,Finset.sum_add_distrib]
    · simp [hu]
  map_smul' := by
    intro r f
    funext u
    by_cases hu : u ∈ Icc (0:ℝ) 1
    · simp only [dif_pos hu,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    · simp [hu]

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

theorem tilt_closed (ha : A.PosDef) (hp : (A+B).PosDef) (hn : (A-B).PosDef)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : (A+x • B).PosDef := by
  rcases hx.1.eq_or_lt with h|h
  · subst x
    simpa [sub_eq_add_neg] using hn
  rcases hx.2.eq_or_lt with v|v
  · subst x
    simpa using hp
  exact tilted_pos ha hp.posSemidef hn.posSemidef ⟨h,v⟩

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

end


/-!
# Entropy represented by a single scalar law

For every F(M,D) with M positive definite, Tr M = 1 and M ± D positive
semidefinite, the same positive functional represents F(M,tD) for every
attenuation t ∈ [-1,1]. We compare second derivatives on the open
interval and use continuity, not invertibility, at its endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set Real
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M D : Sq ι} {t : ℝ}

def deficit (M D : Sq ι) : ℝ :=
  (entropyTrace (M+D) + entropyTrace (M-D))/2 - entropyTrace M

theorem deficit_neg (M D : Sq ι) : deficit M (-D) = deficit M D := by
  unfold deficit
  rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm (entropyTrace (M-D))]

theorem deficit_zero (M : Sq ι) : deficit M 0 = 0 := by
  unfold deficit
  rw [add_zero,sub_zero]
  ring

theorem deficit_cont {X : Type} [TopologicalSpace X] {s : Set X}
    {A B : X → Sq ι} (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ x ∈ s, (A x).PosSemidef)
    (pp : ∀ x ∈ s, (A x+B x).PosSemidef)
    (pn : ∀ x ∈ s, (A x-B x).PosSemidef) :
    ContinuousOn (fun x => deficit (A x) (B x)) s := by
  have a := entropyTrace_cont (s:=s) (ca.add cb) (fun x hx => (pp x hx).isHermitian)
  have b := entropyTrace_cont (s:=s) (ca.sub cb) (fun x hx => (pn x hx).isHermitian)
  have c := entropyTrace_cont (s:=s) ca (fun x hx => (pa x hx).isHermitian)
  exact ((a.add b).div_const 2).sub c

theorem attenuation_cont (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef) :
    ContinuousOn (fun t : ℝ => deficit M (t • D)) (Icc (-1:ℝ) 1) := by
  refine deficit_cont (A:=fun _ => M) (B:=fun t => t • D)
    continuous_const (continuous_id'.smul continuous_const)
    (fun _ _ => hm.posSemidef) (fun _ hx => tilt_semidef hp hn hx) ?_
  intro x hx
  rw [sub_eq_add_neg,← neg_smul]
  exact tilt_semidef hp hn ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem open_window {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ l r, t ∈ Ioo l r ∧ Icc l r ⊆ Ioo a b := by
  refine ⟨(a+t)/2,(b+t)/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  intro x hx
  exact ⟨by linarith [hx.1,ht.1],by linarith [hx.2,ht.2]⟩

def scalarSlope (t x : ℝ) : ℝ := dh (t*x) * x
def scalarCurv (t x : ℝ) : ℝ := (1/(1-(t*x)^2) * x) * x

theorem atten_range {x : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    t*x ∈ Ioo (-1:ℝ) 1 := by
  have h1 := denom_pos hx ht
  have h2 := denom_pos hx (show -t ∈ Ioo (-1:ℝ) 1 from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  constructor <;> linarith

theorem scalar_identity {x : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    (x^2/(1+t*x) + x^2/(1+ -t*x))/2 = scalarCurv t x := by
  have p := denom_pos hx ht
  have q := denom_pos hx (show -t ∈ Ioo (-1:ℝ) 1 from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b=2) :
      (x^2/a+x^2/b)/2 = (1/(a*b)*x)*x := by
    field_simp
    <;> nlinarith [congrArg (fun s => s*x^2) hs]
  unfold scalarCurv
  rw [show 1-(t*x)^2 = (1+t*x)*(1+ -t*x) by ring]
  exact eq _ _ p q (by ring)

theorem Avg.scalar_derivs (v : Avg (-1)) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun s => v.L (fun x => h (s*x))) (v.L (scalarSlope t)) t ∧
    HasDerivAt (fun s => v.L (scalarSlope s)) (v.L (scalarCurv t)) t := by
  obtain ⟨l,r,ht',sub⟩ := open_window ht
  have scale (s x : ℝ) : HasDerivAt (fun v => v*x) x s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const x
  let S := Icc l r ×ˢ Icc (-1:ℝ) 1
  have p : ContinuousOn (fun z : ℝ × ℝ => z.1*z.2) S :=
    (continuous_fst.mul continuous_snd).continuousOn
  have pos (z : ℝ × ℝ) (hz : z ∈ S) := atten_range (sub hz.1) hz.2
  constructor
  · apply v.hasDerivAt (f:=fun s x => h (s*x)) (g:=scalarSlope) _ _ ht'
    · intro s hs x hx
      exact (h_deriv (atten_range (sub hs) hx)).comp s (scale s x)
    · have a := (continuousOn_const.add p).log
        (fun z hz => (denom_pos hz.2 (sub hz.1)).ne')
      have b := (continuousOn_const.sub p).log
        (fun z hz => (sub_pos.mpr (pos z hz).2).ne')
      exact ((a.sub b).div_const 2).mul continuous_snd.continuousOn
  · apply v.hasDerivAt (f:=scalarSlope) (g:=scalarCurv) _ _ ht'
    · intro s hs x hx
      exact ((dh_deriv (atten_range (sub hs) hx)).comp s (scale s x)).mul_const x
    · have den (z : ℝ × ℝ) (hz : z ∈ S) : 1 - (z.1*z.2)^2 ≠ 0 := by
        have h1 := pos z hz
        have h2 := mul_pos (show 0 < 1+z.1*z.2 by linarith [h1.1])
          (sub_pos.mpr h1.2)
        nlinarith
      exact ((continuousOn_const.div (continuousOn_const.sub (p.pow 2)) den).mul
        continuous_snd.continuousOn).mul continuous_snd.continuousOn

def deficitSlope (M D : Sq ι) (t : ℝ) :=
  (gradient (M+t • D) D - gradient (M+(-t) • D) D)/2

theorem UniformAvg.atten_derivs (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun s => deficit M (s • D)) (deficitSlope M D t) t ∧
    HasDerivAt (deficitSlope M D) ((m.law p).L (scalarCurv t)) t := by
  have per (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (fun u => entropyTrace (M+u • D)) (gradient (M+s • D) D) s ∧
      HasDerivAt (fun u => gradient (M+u • D) D) (m.metric (M+s • D) D) s := by
    obtain ⟨l,r,mem,sub⟩ := open_window hs
    have pos (u : ℝ) (hu : u ∈ Icc l r) := tilted_pos hm hp hn (sub hu)
    exact ⟨m.entropyTrace_deriv pos mem,m.gradient_deriv pos mem⟩
  have nt : -t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have d1 := (per t ht).1
  have d2 := (per (-t) nt).1.comp t (hasDerivAt_neg t)
  have d3 := (per t ht).2
  have d4 := (per (-t) nt).2.comp t (hasDerivAt_neg t)
  constructor
  · simpa only [deficit,deficitSlope,Function.comp_def,neg_smul,sub_eq_add_neg,mul_neg_one]
      using ((d1.add d2).div_const 2).sub_const (entropyTrace M)
  · have eq : (m.law p).L (scalarCurv t) =
        (m.metric (M+t • D) D - m.metric (M+(-t) • D) D * (-1))/2 := by
      rw [m.law_contrast p ht,m.law_contrast p nt,mul_neg_one,sub_neg_eq_add,← map_add,
        div_eq_inv_mul,← smul_eq_mul,← map_smul]
      apply (m.law p).congr
      intro x hx
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,← div_eq_inv_mul]
      exact (scalar_identity ht hx).symm
    rw [eq]
    exact (d3.sub d4).div_const 2

theorem constant_on_segment (f : ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt f 0 x) : f b = f 0 := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hb hc hd
  rw [sub_zero,eq_div_iff hb.ne',zero_mul] at h
  exact sub_eq_zero.mp h.symm

/-- Equation (2), obtained without assuming a measurable spectral basis. -/
theorem UniformAvg.representation (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    deficit M (t • D) = (m.law p).L (fun x => h (t*x)) := by
  let v := m.law p
  let g (s : ℝ) := deficitSlope M D s - v.L (scalarSlope s)
  let f (s : ℝ) := deficit M (s • D) - v.L (fun x => h (s*x))
  have gd (s) (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt g 0 s := by
    simpa only [g,sub_self] using
      ((m.atten_derivs p hm hp hn hs).2.sub (v.scalar_derivs hs).2)
  have g0 : g 0 = 0 := by
    have z : scalarSlope 0 = 0 := by funext x; simp [scalarSlope,dh]
    simp [g,deficitSlope,z]
  have ge (s) (hs : s ∈ Ioo (0:ℝ) 1) : g s = 0 := by
    have a (x) (hx : x ∈ Icc (0:ℝ) s) : x ∈ Ioo (-1:ℝ) 1 :=
      ⟨by linarith [hx.1],hx.2.trans_lt hs.2⟩
    exact (constant_on_segment g hs.1
      (fun x hx => (gd x (a x hx)).continuousAt.continuousWithinAt)
      (fun x hx => gd x (a x ⟨hx.1.le,hx.2.le⟩))).trans g0
  have fd (s) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt f 0 s := by
    have h' : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
    rw [← ge s hs]
    exact (m.atten_derivs p hm hp hn h').1.sub (v.scalar_derivs h').1
  have fc : ContinuousOn f (Icc (-1:ℝ) 1) :=
    (attenuation_cont hm hp hn).sub
      (v.continuousOn (F:=fun s x => h (s*x)) isCompact_Icc
        (h_cont.comp (continuous_fst.mul continuous_snd)).continuousOn)
  have f0 : f 0 = 0 := by simp [f,h_zero,deficit_zero]
  have fa : f |t| = 0 := by
    rcases (abs_nonneg t).eq_or_lt with z|lt
    · rw [← z,f0]
    have b := abs_le.mpr ht
    exact (constant_on_segment f lt
      (fc.mono (fun x hx => ⟨by linarith [hx.1],hx.2.trans b⟩))
      (fun x hx => fd x ⟨hx.1,hx.2.trans_le b⟩)).trans f0
  apply sub_eq_zero.mp
  change f t = 0
  rcases le_total 0 t with pt|nt
  · rwa [abs_of_nonneg pt] at fa
  · simpa only [f,abs_of_nonpos nt,neg_smul,deficit_neg,neg_mul,h_neg] using fa

end FormalResearch.Quantum.Erasure

end


/-!
# A uniform tail estimate for the additive shift

Tangent inequalities bound the symmetric entropy difference by the
mixed-pencil quadratic form between its two endpoints. After scaling
the variational trial, that form is bounded by the metric at the shift
direction divided by the shift. No asymptotic spectral estimate or
limit exchange at infinity is assumed.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B Z H K : Sq ι} {s : ℝ}

theorem shift_pos (ha : A.PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    (A+s • Z).PosDef := by
  rw [add_comm]
  exact (hz.smul hs).add_posSemidef ha

theorem shift_plus (A B Z : Sq ι) (s : ℝ) :
    A+s • Z+B = (A+B)+s • Z := by abel

theorem shift_minus (A B Z : Sq ι) (s : ℝ) :
    A+s • Z-B = (A-B)+s • Z := by abel

theorem shift_left (hp : (A+B).PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    (A+s • Z+B).PosDef := by
  rw [shift_plus]
  exact shift_pos hp hz hs

theorem shift_right (hn : (A-B).PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    (A+s • Z-B).PosDef := by
  rw [shift_minus]
  exact shift_pos hn hz hs

theorem gradient_neg (A B : Sq ι) : gradient A (-B) = -gradient A B := by
  simpa using gradient_scale A B (-1)

theorem deficit_nonneg (ha : A.PosDef) (hp : (A+B).PosDef) (hn : (A-B).PosDef) :
    0 ≤ deficit A B := by
  have p := entropy_tangent ha hp
  have n := entropy_tangent ha hn
  rw [show A+B-A = B by abel] at p
  rw [show A-B-A = -B by abel,gradient_neg] at n
  unfold deficit
  linarith

theorem UniformAvg.deficit_le_mixed (m : UniformAvg) (ha : A.PosDef)
    (hp : (A+B).PosDef) (hn : (A-B).PosDef) :
    deficit A B ≤ m.L (mixed (A-B) (A+B) B) := by
  have p := entropy_tangent hp ha
  have n := entropy_tangent hn ha
  rw [show A-(A+B) = -B by abel,gradient_neg] at p
  rw [show A-(A-B) = B by abel] at n
  have e := m.gradient_delta hn hp B (t:=2) (by rw [two_smul]; abel)
  unfold deficit
  linarith

theorem inverse_comparison (h : H.PosDef) (k : K.PosDef)
    (r : (H-s • K).PosSemidef) (hs : 0 < s) (z : ι → ℂ) :
    s * inverseForm H z ≤ inverseForm K z := by
  let y := H⁻¹ *ᵥ z
  have hy : H *ᵥ y = z := inv_solve h z
  have h1 := (Complex.nonneg_iff.mp (r.dotProduct_mulVec_nonneg y)).1
  rw [sub_mulVec,hy,smul_mulVec,dotProduct_sub,dotProduct_smul,Complex.sub_re,
    Complex.smul_re,smul_eq_mul] at h1
  have h2 := form_variational k z (s • y)
  rw [star_smul,star_trivial,mulVec_smul,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,Complex.smul_re,Complex.smul_re,Complex.smul_re,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at h2
  change s * (star z ⬝ᵥ y).re ≤ _
  rw [real_pair_flip]
  linarith only [h2,mul_nonneg hs.le h1]

theorem mixed_shift_bound (h : H.PosSemidef) (k : K.PosSemidef)
    (hz : Z.PosDef) (hs : 0 < s) (B : Sq ι) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    s * mixed (H+s • Z) (K+s • Z) B u ≤ metricAt u Z B := by
  have e : pencil u (H+s • Z) (K+s • Z) - s • pencil u Z Z = pencil u H K := by
    unfold pencil
    rw [kronecker_add,transpose_add,transpose_smul,add_kronecker,kronecker_smul,
      smul_kronecker,smul_add,smul_add,smul_add,smul_comm (1-u) s,smul_comm u s]
    abel
  apply inverse_comparison (pencil_pos hu (shift_pos h hz hs) (shift_pos k hz hs))
    (pencil_pos hu hz hz) _ hs
  rw [e]
  have one : (1:Sq ι).PosSemidef := PosSemidef.one
  exact ((one.kronecker h).smul (sub_nonneg.mpr hu.2)).add
    ((k.transpose.kronecker one).smul hu.1)

theorem UniformAvg.shift_bound (m : UniformAvg) (ha : A.PosSemidef)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    0 ≤ deficit (A+s • Z) B ∧ s * deficit (A+s • Z) B ≤ m.metric Z B := by
  have a := shift_pos ha hz hs
  have b := shift_left hp hz hs
  have c := shift_right hn hz hs
  refine ⟨deficit_nonneg a b c,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (m.deficit_le_mixed a b c) hs.le)
  rw [shift_plus,shift_minus,m.toAvg.mul]
  have mc : ContinuousOn (mixed ((A-B)+s • Z) ((A+B)+s • Z) B) (Icc (0:ℝ) 1) :=
    mixed_cont B (H:=fun _ => (A-B)+s • Z) (K:=fun _ => (A+B)+s • Z)
      continuous_id' continuous_const continuous_const (fun _ hx => hx)
      (fun _ _ => shift_pos hn hz hs) (fun _ _ => shift_pos hp hz hs)
  exact m.toAvg.mono (continuousOn_const.mul mc) (metricAt_cont hz B)
    (fun _ hu => mixed_shift_bound hn hp hz hs B hu)

theorem UniformAvg.unit_metric (m : UniformAvg) (B : Sq ι) :
    m.metric 1 B = (Bᴴ * B).trace.re := by
  refine Eq.trans (m.toAvg.congr (g:=fun _ => (Bᴴ * B).trace.re) ?_) (m.const _)
  intro u hu
  exact metric_solution hu PosDef.one (Matrix.one_mul B) (Matrix.mul_one B)

theorem unit_metric_bound (m : UniformAvg) (B : Sq ι) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    m.metric 1 (x • B) ≤ (Bᴴ * B).trace.re := by
  have p := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self B).trace_nonneg).1
  have b : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  rw [m.unit_metric,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    trace_smul,Complex.smul_re,smul_eq_mul,← pow_two]
  exact mul_le_of_le_one_left p b

end FormalResearch.Quantum.Erasure

end


/-!
# Comparing curvatures on a half-line

An explicit mean-value proof. The two tail bounds are given in scaled
form and can have unrelated constants; no limit at a singular endpoint
and no differentiability at zero are postulated.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set

theorem convex_tail (f g k : ℝ → ℝ) (A B : ℝ)
    (fc : ∀ t : ℝ, 0 < t → ContinuousOn f (Icc 0 t))
    (fg : ∀ t : ℝ, 0 < t → HasDerivAt f (g t) t)
    (gk : ∀ t : ℝ, 0 < t → HasDerivAt g (k t) t)
    (kn : ∀ t : ℝ, 0 < t → 0 ≤ k t)
    (ub : ∀ t : ℝ, 0 < t → t*f t ≤ A)
    (lb : ∀ t : ℝ, 0 < t → -B ≤ t*f t) :
    0 ≤ f 0 := by
  by_contra! h
  let t := (|B|+1)/(-f 0)
  have ht : 0 < t := div_pos (by linarith [abs_nonneg B]) (neg_pos.mpr h)
  have big : t * (-f 0) = |B|+1 := div_mul_cancel₀ _ (neg_pos.mpr h).ne'
  have gain : f 0 < f t := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [big,lb t ht,le_abs_self B]
  obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope f g ht (fc t ht)
    (fun s hs => fg s hs.1)
  have gc : 0 < g c := by
    rw [ec,sub_zero]
    exact div_pos (sub_pos.mpr gain) ht
  let R := (|A| + |f c| + 1)/g c
  have rp : 0 < R := div_pos (by linarith [abs_nonneg A,abs_nonneg (f c)]) gc
  have re : R*g c = |A| + |f c| + 1 := div_mul_cancel₀ _ gc.ne'
  let T := c+1+R
  have ct : c < T := by unfold T; linarith
  have tp := hc.1.trans ct
  have tt : 1 < T := by unfold T; linarith [hc.1]
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope f g ct
    ((fc T tp).mono (fun s hs => ⟨hc.1.le.trans hs.1,hs.2⟩))
    (fun s hs => fg s (hc.1.trans hs.1))
  obtain ⟨v,hv,ev⟩ := exists_hasDerivAt_eq_slope g k hu.1
    (fun s hs => (gk s (hc.1.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => gk s (hc.1.trans hs.1))
  have gcu : g c ≤ g u := by
    have z := kn v (hc.1.trans hv.1)
    rw [ev] at z
    have w := (le_div_iff₀ (sub_pos.mpr hu.1)).mp z
    linarith
  have lower := mul_le_mul_of_nonneg_right gcu (sub_pos.mpr ct).le
  rw [eu,div_mul_cancel₀ _ (sub_pos.mpr ct).ne'] at lower
  have ex : T-c = R+1 := by unfold T; ring
  rw [ex,add_mul,re] at lower
  have high : |A| < f T := by linarith [neg_le_abs (f c)]
  have over := mul_lt_mul_of_pos_right tt ((abs_nonneg A).trans_lt high)
  linarith only [over,high,le_abs_self A,ub T tp]

end FormalResearch.Quantum.Erasure

end
