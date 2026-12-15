import FormalResearch.Quantum.EntropyRepresentation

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

omit [Fintype ι] [DecidableEq ι] in
theorem shift_pos (ha : A.PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    (A+s • Z).PosDef := by
  rw [add_comm]
  exact (hz.smul hs).add_posSemidef ha

omit [Fintype ι] [DecidableEq ι] in
theorem shift_plus (A B Z : Sq ι) (s : ℝ) :
    A+s • Z+B = (A+B)+s • Z := by abel

omit [Fintype ι] [DecidableEq ι] in
theorem shift_minus (A B Z : Sq ι) (s : ℝ) :
    A+s • Z-B = (A-B)+s • Z := by abel

omit [Fintype ι] [DecidableEq ι] in
theorem shift_left (hp : (A+B).PosSemidef) (hz : Z.PosDef) (hs : 0 < s) :
    (A+s • Z+B).PosDef := by
  rw [shift_plus]
  exact shift_pos hp hz hs

omit [Fintype ι] [DecidableEq ι] in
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
