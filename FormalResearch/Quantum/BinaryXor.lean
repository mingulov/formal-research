import FormalResearch.Quantum.ErasureDeficit

/-!
# The upper XOR bound with binary classical–quantum side information

Each pair of positive semidefinite matrices contains the *subnormalized*
branches for bit zero and bit one. Independence is explicit in the
tensor products. The conditional entropy of a pair is the von Neumann
entropy of its block-diagonal state minus the entropy of its marginal.
Logarithms are natural.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {P Q : Sq ι} {R S : Sq κ}

def conditional (P Q : Sq ι) :=
  entropyTrace (P+Q) - entropyTrace P - entropyTrace Q

def xorZero (P Q : Sq ι) (R S : Sq κ) := P ⊗ₖ R + Q ⊗ₖ S

def xorOne (P Q : Sq ι) (R S : Sq κ) := P ⊗ₖ S + Q ⊗ₖ R

theorem trace_scale (hp : P.PosSemidef) {c : ℝ} (hc : 0 < c) :
    entropyTrace (c • P) = c*entropyTrace P + (c*log c)*P.trace.re := by
  let f (z : ℝ) := z*log z
  have cf : Continuous f := Real.continuous_mul_log
  have e : (fun x => f (c*x)) = fun x => c * f x + (c*log c)*x := by
    funext x
    unfold f
    by_cases h : x = 0
    · simp [h]
    rw [Real.log_mul hc.ne' h]
    ring
  have v := cfc_comp_const_mul c f P cf.continuousOn hp.isHermitian.isSelfAdjoint
  rw [e,cfc_add P (fun x => c*f x) (fun x => (c*log c)*x)
    (continuous_const.mul cf).continuousOn (continuous_const.mul continuous_id').continuousOn,
    cfc_const_mul c f P cf.continuousOn,
    cfc_const_mul_id _ _ hp.isHermitian.isSelfAdjoint] at v
  change (cfc f (c • P)).trace.re = _
  rw [← v,trace_add,trace_smul,trace_smul,Complex.add_re,Complex.smul_re,Complex.smul_re,
    smul_eq_mul,smul_eq_mul]
  rfl

theorem trace_double (hp : P.PosSemidef) :
    entropyTrace ((2:ℝ) • P) = 2*entropyTrace P + (2*log 2)*P.trace.re :=
  trace_scale hp (by norm_num)

omit [Fintype ι] [DecidableEq ι] in
theorem branches (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    ((P+Q)+(P-Q)).PosSemidef ∧ ((P+Q)-(P-Q)).PosSemidef := by
  rw [show (P+Q)+(P-Q) = P+P by abel,show (P+Q)-(P-Q) = Q+Q by abel]
  exact ⟨hp.add hp,hq.add hq⟩

theorem conditional_deficit (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tr : (P+Q).trace = 1) : deficit (P+Q) (P-Q) = log 2 - conditional P Q := by
  have m : P.trace.re + Q.trace.re = 1 := by
    rw [← Complex.add_re,← trace_add,tr,Complex.one_re]
  rw [deficit,show (P+Q)+(P-Q) = (2:ℝ) • P by rw [two_smul]; abel,
    show (P+Q)-(P-Q) = (2:ℝ) • Q by rw [two_smul]; abel,
    trace_double hp,trace_double hq,conditional]
  linarith only [congrArg (fun t => log 2*t) m]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem xor_marginal (P Q : Sq ι) (R S : Sq κ) :
    xorZero P Q R S + xorOne P Q R S = (P+Q) ⊗ₖ (R+S) := by
  unfold xorZero xorOne
  rw [add_kronecker,kronecker_add,kronecker_add]
  abel

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem xor_contrast (P Q : Sq ι) (R S : Sq κ) :
    xorZero P Q R S - xorOne P Q R S = (P-Q) ⊗ₖ (R-S) := by
  ext i j
  simp only [xorZero,xorOne,Matrix.add_apply,Matrix.sub_apply,kroneckerMap_apply]
  ring

/-- Hirche–Reeb Conjecture VII.2 (upper bound), in nats. The marginal
may be singular, the bit priors may be biased and the two subnormalized
states of either system need not commute. -/
theorem binary_xor_entropy
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tn : (R+S).trace = 1) :
    conditional (xorZero P Q R S) (xorOne P Q R S) ≤
      log 2 - (log 2 - conditional P Q) * (log 2 - conditional R S) / log 2 := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have tr : (xorZero P Q R S + xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tm,tn,one_mul]
  have v := erasure_deficit (hp.add hq) tm (branches hp hq).1 (branches hp hq).2
    (hr.add hs) tn (branches hr hs).1 (branches hr hs).2
  rw [conditional_deficit hp hq tm,conditional_deficit hr hs tn,
    ← xor_marginal,← xor_contrast,conditional_deficit z o tr] at v
  rw [le_sub_comm,div_le_iff₀ (Real.log_pos (by norm_num)),mul_comm (_ - _) (log 2)]
  exact v

end FormalResearch.Quantum.Erasure
