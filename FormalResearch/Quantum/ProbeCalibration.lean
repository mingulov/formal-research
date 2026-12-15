import FormalResearch.Quantum.ProbeBounds
import FormalResearch.Quantum.ErasureEquality

/-!
# Calibrating the moment gap without access to the spectral law

A signal needs just two evaluations of the information deficit after
binary noise. Its lower and upper calibration constants are explicit,
source-independent and strictly positive. Filling any missing support
with erasure mass is an exact operation even for the attenuated tests.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D : Sq ι} {N E : Sq κ}

def ProbePair.signal (q : ProbePair) (M D : Sq ι) :=
  h q.hi * deficit M (q.lo • D) - h q.lo * deficit M (q.hi • D)

def ProbePair.reading (q : ProbePair) (M D : Sq ι) := q.signal M D / q.upper

theorem ProbePair.lo_unit (q : ProbePair) : q.lo ∈ Icc (-1:ℝ) 1 :=
  ⟨by linarith [q.pos],q.lo_in.2.le⟩

theorem ProbePair.hi_unit (q : ProbePair) : q.hi ∈ Icc (-1:ℝ) 1 :=
  ⟨by linarith [q.hi_in.1],q.hi_in.2.le⟩

theorem ProbePair.calibrate (q : ProbePair) (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef) :
    q.lower*m.momentGap p ≤ q.signal M D ∧ q.signal M D ≤ q.upper*m.momentGap p := by
  have e : q.signal M D = (m.law p).L q.response := by
    rw [signal,m.representation p hm hp hn q.lo_unit,m.representation p hm hp hn q.hi_unit,
      (m.law p).mul,(m.law p).mul,← map_sub]
    rfl
  rw [e,UniformAvg.momentGap,(m.law p).mul,(m.law p).mul]
  exact ⟨(m.law p).mono (continuous_const.mul defect_cont).continuousOn
    q.response_cont.continuousOn (fun _ hx => (q.bounds hx).1),
    (m.law p).mono q.response_cont.continuousOn (continuous_const.mul defect_cont).continuousOn
      (fun _ hx => (q.bounds hx).2)⟩

/-- An exact normalization device, not a hypothesis on a source.
Existence is proved below without a rank assumption. -/
structure FullLift (M D : Sq ι) where
  K : Sq ι
  c : ℝ
  pos : 0 < c
  fill : K.PosSemidef
  perp : M*K = 0
  full : (M+K).PosDef
  mass : (c • (M+K)).trace = 1
  base : M.PosSemidef
  plus : (M+D).PosSemidef
  minus : (M-D).PosSemidef

theorem full_lift [Nonempty ι]
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef) :
    Nonempty (FullLift M D) := by
  obtain ⟨K,hk,mk,pd⟩ := kernel_fill hm
  obtain ⟨c,hc,tm⟩ := trace_normalizer pd
  exact ⟨K,c,hc,hk,mk,pd,tm,hm,hp,hn⟩

def FullLift.A (t : FullLift M D) := t.c • (M+t.K)
def FullLift.B (t : FullLift M D) := t.c • D

omit [DecidableEq ι] in
theorem FullLift.pd (t : FullLift M D) : t.A.PosDef := t.full.smul t.pos

omit [DecidableEq ι] in
theorem FullLift.add_psd (t : FullLift M D) : (M+t.K+D).PosSemidef := by
  rw [show M+t.K+D = M+D+t.K by abel]
  exact t.plus.add t.fill

omit [DecidableEq ι] in
theorem FullLift.sub_psd (t : FullLift M D) : (M+t.K-D).PosSemidef := by
  rw [show M+t.K-D = M-D+t.K by abel]
  exact t.minus.add t.fill

omit [DecidableEq ι] in
theorem FullLift.left (t : FullLift M D) : (t.A+t.B).PosSemidef := by
  rw [A,B,← smul_add]
  exact t.add_psd.smul t.pos.le

omit [DecidableEq ι] in
theorem FullLift.right (t : FullLift M D) : (t.A-t.B).PosSemidef := by
  rw [A,B,← smul_sub]
  exact t.sub_psd.smul t.pos.le

def FullLift.laws (t : FullLift M D) : Laws t.A t.B :=
  fun _ hu => Classical.choice (point_law hu t.pd t.mass t.left t.right)

theorem FullLift.attenuation (t : FullLift M D) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    deficit t.A (x • t.B) = t.c * deficit M (x • D) := by
  rw [A,B,smul_comm x t.c,
    deficit_scale t.full.posSemidef (tilt_semidef t.add_psd t.sub_psd hx)
      (tilt_minus t.add_psd t.sub_psd hx) t.pos,
    deficit_fill t.base (tilt_semidef t.plus t.minus hx)
      (tilt_minus t.plus t.minus hx) t.fill t.perp]

theorem FullLift.original (t : FullLift M D) : deficit t.A t.B = t.c * deficit M D := by
  simpa only [one_smul] using t.attenuation (x:=1) ⟨by norm_num,le_rfl⟩

theorem FullLift.signals (t : FullLift M D) (q : ProbePair) :
    q.signal t.A t.B = t.c * q.signal M D := by
  rw [ProbePair.signal,t.attenuation q.lo_unit,t.attenuation q.hi_unit,ProbePair.signal]
  ring

theorem FullLift.parity (t : FullLift M D) (v : FullLift N E) :
    deficit (t.A ⊗ₖ v.A) (t.B ⊗ₖ v.B) = t.c*v.c * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  rw [A,A,B,B,smul_kronecker,kronecker_smul,smul_smul,
    smul_kronecker,kronecker_smul,smul_smul,
    deficit_scale (t.full.posSemidef.kronecker v.full.posSemidef)
      (joint_psd t.add_psd t.sub_psd v.add_psd v.sub_psd)
      (joint_minus t.add_psd t.sub_psd v.add_psd v.sub_psd) (mul_pos t.pos v.pos),
    pair_fill t.base t.plus t.minus t.fill t.perp v.base v.plus v.minus v.fill v.perp]

def FullLift.gap (t : FullLift M D) (m : UniformAvg) := m.momentGap t.laws / t.c

theorem FullLift.gap_nonneg (t : FullLift M D) (m : UniformAvg) : 0 ≤ t.gap m :=
  div_nonneg (m.gap_nonneg t.laws) t.pos.le

theorem FullLift.control (t : FullLift M D) (m : UniformAvg) (q : ProbePair) :
    q.lower * t.gap m ≤ q.signal M D ∧ q.signal M D ≤ q.upper * t.gap m := by
  have v := q.calibrate m t.laws t.pd t.left t.right
  rw [t.signals] at v
  rw [gap,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ t.pos,le_div_iff₀ t.pos,
    mul_comm (q.signal M D)]
  exact v

theorem FullLift.remainder (t : FullLift M D) (v : FullLift N E) (m : UniformAvg) :
    deficit M D * deficit N E + tailMass/2 * t.gap m * v.gap m ≤
      log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  have e := m.quantitative_erasure t.laws v.laws t.pd t.mass t.left t.right
    v.pd v.left v.right
  rw [t.original,v.original,t.parity] at e
  have a : t.c * t.gap m = m.momentGap t.laws := mul_div_cancel₀ _ t.pos.ne'
  have b : v.c * v.gap m = m.momentGap v.laws := mul_div_cancel₀ _ v.pos.ne'
  rw [← a,← b] at e
  apply le_of_mul_le_mul_left _ (mul_pos t.pos v.pos)
  linarith only [e]

theorem FullLift.gap_iff (t : FullLift M D) (m : UniformAvg) :
    t.gap m = 0 ↔ ErasureSplit M D := by
  constructor
  · intro eq
    have e := (div_eq_zero_iff.mp eq).resolve_right t.pos.ne'
    have r := m.gap_ternary t.laws t.pd t.left t.right e
    have s := (r.unscale t.pos).restrict t.base t.plus t.minus t.fill t.perp t.full
    exact s.split t.base (contrast_hermitian t.base.isHermitian t.plus.isHermitian)
  · intro s
    by_contra h
    have e := t.remainder t m
    have pos := (t.gap_nonneg m).lt_of_ne (Ne.symm h)
    linarith only [e,s.equality t.base t.plus t.minus,
      mul_pos (mul_pos (half_pos tailMass_pos) pos) pos]

end FormalResearch.Quantum.Erasure
