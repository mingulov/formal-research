import FormalResearch.Quantum.ProbeCalibration

/-!
# Entropy-only erasure test and quantitative parity bound

Evaluate each input's conditional entropy after two independent
binary symmetric noise levels. The resulting nonnegative witness
vanishes exactly on erasures. The parity bound below has no unknown
spectral data, no auxiliary full-rank assumption, and permits different
probe pairs for the two inputs.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D P Q : Sq ι} {N E R S : Sq κ}

def ProbePair.retention (q : ProbePair) := q.lower/q.upper

theorem ProbePair.retention_pos (q : ProbePair) : 0 < q.retention :=
  div_pos q.lower_pos q.upper_pos

theorem FullLift.bracket (t : FullLift M D) (m : UniformAvg) (q : ProbePair) :
    q.retention * t.gap m ≤ q.reading M D ∧ q.reading M D ≤ t.gap m := by
  obtain ⟨a,b⟩ := t.control m q
  rw [ProbePair.reading,ProbePair.retention,div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right q.upper_pos,div_le_iff₀ q.upper_pos,mul_comm (t.gap m)]
  exact ⟨a,b⟩

theorem FullLift.detect (t : FullLift M D) (m : UniformAvg) (q : ProbePair) :
    0 ≤ q.reading M D ∧ (q.reading M D = 0 ↔ ErasureSplit M D) := by
  obtain ⟨a,b⟩ := t.bracket m q
  have n := t.gap_nonneg m
  have nn := (mul_nonneg q.retention_pos.le n).trans a
  refine ⟨nn,?_⟩
  rw [← t.gap_iff m]
  constructor
  · intro e
    rw [e] at a
    exact le_antisymm (nonpos_of_mul_nonpos_right a q.retention_pos) n
  · intro e
    exact le_antisymm (b.trans e.le) nn

theorem ProbePair.direct_remainder [Nonempty ι] [Nonempty κ] (q r : ProbePair)
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    deficit M D * deficit N E + tailMass/2 * q.reading M D * r.reading N E ≤
      log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  obtain ⟨t⟩ := full_lift hm hp hn
  obtain ⟨v⟩ := full_lift ha hb hc
  obtain ⟨m⟩ := uniform_exists
  refine le_trans (add_le_add le_rfl ?_) (t.remainder v m)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (t.bracket m q).2 (half_pos tailMass_pos).le)
    (v.bracket m r).2 (v.detect m r).1 (mul_nonneg (half_pos tailMass_pos).le (t.gap_nonneg m))

/-- The subnormalized zero branch after a bit flip of probability
(1−x)/2. Swapping the two matrix arguments gives the one branch. -/
def noise (x : ℝ) (P Q : Sq ι) := ((1+x)/2) • P + ((1-x)/2) • Q

omit [Fintype ι] [DecidableEq ι] in
theorem noise_pos (hp : P.PosSemidef) (hq : Q.PosSemidef) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    (noise x P Q).PosSemidef :=
  (hp.smul (by linarith [hx.1] : 0 ≤ (1+x)/2)).add
    (hq.smul (by linarith [hx.2] : 0 ≤ (1-x)/2))

omit [Fintype ι] [DecidableEq ι] in
theorem noise_sum (x : ℝ) (P Q : Sq ι) : noise x P Q + noise x Q P = P+Q := by
  let a := (1+x)/2
  let b := (1-x)/2
  have v : a+b = 1 := by unfold a b; ring
  change a • P + b • Q + (a • Q + b • P) = _
  rw [show a • P + b • Q + (a • Q + b • P) = (a • P + b • P) + (a • Q + b • Q) by abel,
    ← add_smul,← add_smul,v,one_smul,one_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem noise_diff (x : ℝ) (P Q : Sq ι) : noise x P Q - noise x Q P = x • (P-Q) := by
  let a := (1+x)/2
  let b := (1-x)/2
  have v : a-b = x := by unfold a b; ring
  change a • P + b • Q - (a • Q + b • P) = _
  rw [show a • P + b • Q - (a • Q + b • P) = (a • P - b • P) - (a • Q - b • Q) by abel,
    ← sub_smul,← sub_smul,v,smul_sub]

def noisyDeficit (x : ℝ) (P Q : Sq ι) :=
  log 2 - conditionalEntropy (cq (noise x P Q) (noise x Q P))

theorem noisy_deficit_eq (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tm : (P+Q).trace = 1) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    noisyDeficit x P Q = deficit (P+Q) (x • (P-Q)) := by
  have p := noise_pos hp hq hx
  have n := noise_pos hq hp hx
  have tr : (noise x P Q + noise x Q P).trace = 1 := by rw [noise_sum,tm]
  rw [noisyDeficit,conditional_eq p n,← conditional_deficit p n tr,noise_sum,noise_diff]

/-- Observable solely from a pair of conditional entropy values after
binary noise. No spectral moments or chosen lifts occur in this definition. -/
def ProbePair.observed (q : ProbePair) (P Q : Sq ι) :=
  (h q.hi * noisyDeficit q.lo P Q - h q.lo * noisyDeficit q.hi P Q) / q.upper

theorem ProbePair.observed_eq (q : ProbePair) (hp : P.PosSemidef)
    (hq : Q.PosSemidef) (tm : (P+Q).trace = 1) :
    q.observed P Q = q.reading (P+Q) (P-Q) := by
  rw [observed,noisy_deficit_eq hp hq tm q.lo_unit,noisy_deficit_eq hp hq tm q.hi_unit]
  rfl

theorem ProbePair.erasure_test (q : ProbePair) (hp : P.PosSemidef)
    (hq : Q.PosSemidef) (tm : (P+Q).trace = 1) :
    0 ≤ q.observed P Q ∧ (q.observed P Q = 0 ↔ ErasureExperiment P Q) := by
  have := nonempty_of_trace tm
  obtain ⟨t⟩ := full_lift (hp.add hq) (branches hp hq).1 (branches hp hq).2
  obtain ⟨m⟩ := uniform_exists
  rw [q.observed_eq hp hq tm,erasure_experiment_iff]
  exact t.detect m q

/-- An explicit quantitative upper bound. The correction is strictly
positive unless at least one experiment is an erasure. -/
theorem binary_xor_quantitative (q r : ProbePair)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tn : (R+S).trace = 1) :
    conditionalEntropy (cq (xorZero P Q R S) (xorOne P Q R S)) ≤
      log 2 - ((log 2 - conditionalEntropy (cq P Q)) * (log 2 - conditionalEntropy (cq R S)) +
        tailMass/2 * q.observed P Q * r.observed R S) / log 2 := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have tr : (xorZero P Q R S + xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tm,tn,one_mul]
  have := nonempty_of_trace tm
  have := nonempty_of_trace tn
  have e := q.direct_remainder r (hp.add hq) (branches hp hq).1 (branches hp hq).2
    (hr.add hs) (branches hr hs).1 (branches hr hs).2
  rw [conditional_deficit hp hq tm,conditional_deficit hr hs tn,← xor_marginal,
    ← xor_contrast,conditional_deficit z o tr] at e
  rw [conditional_eq z o,conditional_eq hp hq,conditional_eq hr hs,q.observed_eq hp hq tm,
    r.observed_eq hr hs tn,le_sub_comm,div_le_iff₀ (Real.log_pos (by norm_num)),
    mul_comm (_ - _) (log 2)]
  exact e

end FormalResearch.Quantum.Erasure
