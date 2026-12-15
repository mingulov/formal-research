import FormalResearch.Quantum.OneNoiseSharp
import FormalResearch.Quantum.EntropyProbes

/-!
# One additional entropy reading per input

At any fixed interior attenuation t, take the reading
    log(2) F(t) - h(t) F(1).
The base value F(1) is already present in the original inequality.
The two inputs may use different attenuations. There is no upper
cutoff on t below 1. A matching lower example is scalar.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D P Q : Sq ι} {N E R S : Sq κ} {t u : ℝ}

theorem probed_unit (ht : t ∈ Ioo (0:ℝ) 1) : t ∈ Icc (-1:ℝ) 1 :=
  ⟨by linarith [ht.1],ht.2.le⟩

def oneSignal (t : ℝ) (M D : Sq ι) :=
  log 2 * deficit M (t • D) - h t * deficit M D

theorem UniformAvg.one_signal (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    oneSignal t M D = (m.law p).L (kernel t) := by
  have one := m.representation p hm hp hn (t:=1) ⟨by norm_num,le_rfl⟩
  simp only [one_smul,one_mul] at one
  rw [oneSignal,m.representation p hm hp hn ht,one,(m.law p).mul,
    (m.law p).mul,← map_sub]
  rfl

theorem UniformAvg.one_slice (m : UniformAvg) (q : Laws N E)
    (ha : N.PosDef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    kernel t x * oneSignal u N E ≤ probeCap t u * oneSignal x N E := by
  rw [m.one_signal q ha hb hc (probed_unit hu),m.one_signal q ha hb hc hx,
    (m.law q).mul,(m.law q).mul]
  exact (m.law q).mono (continuous_const.mul (kernel_cont u)).continuousOn
    (continuous_const.mul (kernel_cont x)).continuousOn (fun _ hy => kernel_single ht hu hx hy)

theorem UniformAvg.one_noise (m : UniformAvg) (p : Laws M D) (q : Laws N E)
    (hm : M.PosDef) (tm : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosDef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    oneSignal t M D * oneSignal u N E ≤ probeCap t u *
      (log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) - deficit M D * deficit N E) := by
  have one := m.representation p hm hp hn (t:=1) ⟨by norm_num,le_rfl⟩
  simp only [one_smul,one_mul] at one
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (m.classicalization p hm tm hp hn ha.posSemidef hb hc)
      (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le) _) (probeCap_pos ht hu).le)
  rw [m.one_signal p hm hp hn (probed_unit ht),one,mul_comm ((m.law p).L _),
    mul_comm ((m.law p).L _),(m.law p).mul,(m.law p).mul,(m.law p).mul,
    ← map_sub,(m.law p).mul]
  apply (m.law p).mono (continuous_const.mul (kernel_cont t)).continuousOn
    (continuousOn_const.mul ((continuousOn_const.mul (attenuation_cont ha hb hc)).sub
      (continuous_const.mul h_cont).continuousOn))
  intro x hx
  simpa only [Pi.mul_apply,Pi.sub_apply,oneSignal,mul_comm (kernel t x),mul_comm (h x)] using
    m.one_slice q ha hb hc ht hu hx

theorem FullLift.one_signal (v : FullLift M D) (ht : t ∈ Ioo (0:ℝ) 1) :
    oneSignal t v.A v.B = v.c * oneSignal t M D := by
  rw [oneSignal,v.attenuation (probed_unit ht),v.original,oneSignal]
  ring

theorem one_noise [Nonempty ι] [Nonempty κ]
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    oneSignal t M D * oneSignal u N E ≤ probeCap t u *
      (log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) - deficit M D * deficit N E) := by
  obtain ⟨v⟩ := full_lift hm hp hn
  obtain ⟨w⟩ := full_lift ha hb hc
  obtain ⟨m⟩ := uniform_exists
  have e := m.one_noise v.laws w.laws v.pd v.mass v.left v.right w.pd w.left w.right ht hu
  rw [v.one_signal ht,w.one_signal hu,v.original,w.original,v.parity] at e
  apply le_of_mul_le_mul_left _ (mul_pos v.pos w.pos)
  linarith only [e]

theorem one_signal_test [Nonempty ι]
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ oneSignal t M D ∧ (oneSignal t M D = 0 ↔ ErasureSplit M D) := by
  obtain ⟨v⟩ := full_lift hm hp hn
  obtain ⟨m⟩ := uniform_exists
  have a := m.attenuation_remainder v.laws v.pd v.left v.right (probed_unit ht)
  have e : tailMass/2 * defect t * v.gap m ≤ oneSignal t M D := by
    apply le_of_mul_le_mul_left _ v.pos
    have m0 : v.c * v.gap m = m.momentGap v.laws := mul_div_cancel₀ _ v.pos.ne'
    rw [← v.one_signal ht,oneSignal,mul_left_comm v.c,m0]
    exact le_sub_iff_add_le'.mpr a
  have p := mul_pos (half_pos tailMass_pos)
    (show 0 < defect t from mul_pos (pow_pos ht.1 _) (by nlinarith [ht.1,ht.2]))
  have n := (mul_nonneg p.le (v.gap_nonneg m)).trans e
  refine ⟨n,?_,?_⟩
  · intro eq
    rw [eq] at e
    exact (v.gap_iff m).mp (le_antisymm (nonpos_of_mul_nonpos_right e p) (v.gap_nonneg m))
  intro s
  have b := one_noise hm hp hn hm hp hn ht ht
  rw [← s.equality hm hp hn,sub_self,mul_zero] at b
  exact le_antisymm (by nlinarith) n

/-- Only conditional entropies of the unperturbed input and the input
after bit-flip probability (1−t)/2. -/
def oneReading (t : ℝ) (P Q : Sq ι) :=
  log 2 * noisyDeficit t P Q - h t * (log 2 - conditionalEntropy (cq P Q))

theorem one_reading_eq (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (ht : t ∈ Ioo (0:ℝ) 1) : oneReading t P Q = oneSignal t (P+Q) (P-Q) := by
  rw [oneReading,noisy_deficit_eq hp hq tm (probed_unit ht),conditional_eq hp hq,
    ← conditional_deficit hp hq tm]
  rfl

theorem one_noise_erasure (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ oneReading t P Q ∧ (oneReading t P Q = 0 ↔ ErasureExperiment P Q) := by
  have := nonempty_of_trace tm
  rw [one_reading_eq hp hq tm ht,erasure_experiment_iff]
  exact one_signal_test (hp.add hq) (branches hp hq).1 (branches hp hq).2 ht

def xorSlack (P Q : Sq ι) (R S : Sq κ) :=
  log 2 * (log 2 - conditionalEntropy (cq (xorZero P Q R S) (xorOne P Q R S))) -
  (log 2 - conditionalEntropy (cq P Q)) * (log 2 - conditionalEntropy (cq R S))

theorem xor_slack_eq
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tn : (R+S).trace = 1) :
    xorSlack P Q R S =
      log 2 * deficit ((P+Q) ⊗ₖ (R+S)) ((P-Q) ⊗ₖ (R-S)) -
      deficit (P+Q) (P-Q) * deficit (R+S) (R-S) := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have tr : (xorZero P Q R S + xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tm,tn,one_mul]
  rw [conditional_deficit hp hq tm,conditional_deficit hr hs tn,← xor_marginal,
    ← xor_contrast,conditional_deficit z o tr,xorSlack,conditional_eq z o,
    conditional_eq hp hq,conditional_eq hr hs]

theorem one_noise_bound
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tn : (R+S).trace = 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    oneReading t P Q * oneReading u R S ≤ probeCap t u * xorSlack P Q R S := by
  have := nonempty_of_trace tm
  have := nonempty_of_trace tn
  rw [xor_slack_eq hp hq tm hr hs tn,one_reading_eq hp hq tm ht,one_reading_eq hr hs tn hu]
  exact one_noise (hp.add hq) (branches hp hq).1 (branches hp hq).2
    (hr.add hs) (branches hr hs).1 (branches hr hs).2 ht hu

/-- One additional noisy entropy per source suffices. The correction
is strictly positive iff neither source is an erasure. -/
theorem binary_xor_one_noise
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tn : (R+S).trace = 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    conditionalEntropy (cq (xorZero P Q R S) (xorOne P Q R S)) ≤
      log 2 - ((log 2 - conditionalEntropy (cq P Q)) * (log 2 - conditionalEntropy (cq R S)) +
        oneReading t P Q * oneReading u R S / probeCap t u) / log 2 := by
  have e := one_noise_bound hp hq tm hr hs tn ht hu
  rw [mul_comm (probeCap t u),← div_le_iff₀ (probeCap_pos ht hu),xorSlack] at e
  rw [le_sub_comm,div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith only [e]

end FormalResearch.Quantum.Erasure
