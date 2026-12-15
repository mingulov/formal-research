import FormalResearch.Quantum.RenyiPower

/-!
# Literal CQ Rényi entropy and XOR coordinates

For an integer order m > 1, use the unoptimized down-arrow
sandwiched entropy. W is the marginal to power (1−m)/(2m).
The repeated diagonal block is the identity on the classical bit
tensored with W. Its action is evaluated before taking any trace.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

def k (m : ℕ) (T : Sq (ι ⊕ ι)) : ℝ :=
  let W := value (exponent m) (marginal T)
  ((cq W W * T * cq W W)^m).trace.re

def entropy (m : ℕ) (T : Sq (ι ⊕ ι)) : ℝ := log (k m T) / (1-(m:ℝ))

def scalar (m : ℕ) (T : Sq (ι ⊕ ι)) : ℝ := exp ((1-(m:ℝ))*entropy m T)

def bec (m : ℕ) (a b : ℝ) :=
  let δ : ℝ := 2 / 2^m
  log ((δ-a)*(δ-b)/(1-δ)+δ) / (1-(m:ℝ))

def total (m : ℕ) (P Q : Sq ι) := sandwich m (P+Q) (P+Q)
def bias (m : ℕ) (P Q : Sq ι) := sandwich m (P+Q) (P-Q)

theorem scalar_eq (m : ℕ) (hm : 1 < m) (T : Sq (ι ⊕ ι)) (h : 0 < k m T) :
    scalar m T = k m T := by
  have neq : 1-(m:ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast hm))
  rw [scalar,entropy,mul_div_cancel₀ _ neq,Real.exp_log h]

theorem k_blocks (m : ℕ) (P Q : Sq ι) : k m (cq P Q) =
    (sandwich m (P+Q) P ^ m).trace.re + (sandwich m (P+Q) Q ^ m).trace.re := by
  have mul (A B C D : Sq ι) : cq A B * cq C D = cq (A*C) (B*D) := by
    simp [cq,fromBlocks_multiply]
  have pow (A B : Sq ι) : cq A B ^ m = cq (A^m) (B^m) := fromBlocks_diagonal_pow _ _ _
  simp only [k,cq_marginal,mul,pow,cq_trace,trace_add,Complex.add_re,sandwich]

theorem combined (m : ℕ) (P Q : Sq ι) :
    total m P Q + bias m P Q = (2:ℝ) • sandwich m (P+Q) P ∧
    total m P Q - bias m P Q = (2:ℝ) • sandwich m (P+Q) Q := by
  simp only [total,bias,sandwich,Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,two_smul]
  constructor <;> abel

theorem k_coordinates (m : ℕ) (P Q : Sq ι) :
    (2:ℝ)^m * k m (cq P Q) =
      ((total m P Q + bias m P Q)^m).trace.re +
      ((total m P Q - bias m P Q)^m).trace.re := by
  rw [k_blocks,(combined m P Q).1,(combined m P Q).2,smul_pow,smul_pow,
    trace_smul,trace_smul,Complex.smul_re,Complex.smul_re,mul_add]
  rfl

theorem total_norm (m : ℕ) (hm : 0 < m) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tr : (P+Q).trace = 1) : ((total m P Q)^m).trace.re = 1 := by
  rw [total,sandwich_scale (hp.add hq) hm,tr,Complex.one_re]

theorem coordinate_psd (m : ℕ) (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    (total m P Q).PosSemidef ∧ (bias m P Q).IsHermitian ∧
    (total m P Q + bias m P Q).PosSemidef ∧ (total m P Q - bias m P Q).PosSemidef := by
  have a := sandwich_psd m (P+Q) (hp.add hq)
  have plus : (total m P Q + bias m P Q).PosSemidef := by
    rw [(combined m P Q).1]
    exact (sandwich_psd m _ hp).smul (by norm_num)
  refine ⟨a,contrast_hermitian a.isHermitian plus.isHermitian,plus,?_⟩
  rw [(combined m P Q).2]
  exact (sandwich_psd m _ hq).smul (by norm_num)

theorem sandwich_tensor (m : ℕ) (ha : A.PosSemidef) (hn : N.PosSemidef)
    (B : Sq ι) (E : Sq κ) :
    sandwich m (A ⊗ₖ N) (B ⊗ₖ E) = sandwich m A B ⊗ₖ sandwich m N E := by
  rw [sandwich,value_tensor ha hn,← mul_kronecker_mul,← mul_kronecker_mul]
  rfl

theorem coordinates_xor (m : ℕ) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hr : R.PosSemidef) (hs : S.PosSemidef) :
    total m (xorZero P Q R S) (xorOne P Q R S) = total m P Q ⊗ₖ total m R S ∧
    bias m (xorZero P Q R S) (xorOne P Q R S) = bias m P Q ⊗ₖ bias m R S := by
  simp only [total,bias,xor_marginal,xor_contrast,sandwich_tensor m (hp.add hq) (hr.add hs)]
  exact ⟨trivial,trivial⟩

end FormalResearch.Quantum.Renyi
