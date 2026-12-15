import FormalResearch.Quantum.PetzDownRegion

/-!
# Two sandwiched boundary values

Two identical branches have entropy log 2, whereas orthogonal
branches have entropy zero. The order can be any integer above one.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem down_identical (s : State P P) (hm : 1 < m) :
    entropy m (cq P P) = log 2 := by
  have n : (1:ℝ) < m := by exact_mod_cast hm
  have h := total_norm m (by omega) s.left s.right s.norm
  rw [← sum_sandwich,← two_smul ℝ (sandwich m (P+P) P),smul_pow,trace_smul,
    Complex.smul_re,smul_eq_mul] at h
  have g : k m (cq P P) = 2/2^m := by
    rw [k_blocks,eq_div_iff (by positivity)]
    linarith
  rw [entropy,g,Real.log_div (by norm_num) (by positivity),Real.log_pow,
    div_eq_iff (by linarith : 1-(m:ℝ) ≠ 0)]
  ring

theorem down_orthogonal (s : State P Q) (p : P*Q = 0) (hm : 0 < m) :
    entropy m (cq P Q) = 0 := by
  let Z := value (exponent m) (P+Q)
  have f : Commute (P+Q) P := by
    show (P+Q)*P = P*(P+Q)
    rw [Matrix.add_mul,Matrix.mul_add,p,perp_reverse s.left.isHermitian s.right.isHermitian p]
  have z : Commute Z P := f.cfc_real _
  have g : sandwich m (P+Q) P * sandwich m (P+Q) Q = 0 := by
    change Z*P*Z*(Z*Q*Z) = _
    rw [Matrix.mul_assoc Z P,z.symm.eq,Matrix.mul_assoc Z (Z*P),Matrix.mul_assoc,
      Matrix.mul_assoc Z Q,← Matrix.mul_assoc P Z,z.symm.eq,Matrix.mul_assoc Z P,← Matrix.mul_assoc P Q,p]
    simp
  have e := perp_reverse (sandwich_psd m (P+Q) s.left).isHermitian
    (sandwich_psd m (P+Q) s.right).isHermitian g
  have h := total_norm m hm s.left s.right s.norm
  rw [← sum_sandwich,Six.orth_power g e hm,trace_add,Complex.add_re] at h
  rw [entropy,k_blocks,h,Real.log_one,zero_div]

end FormalResearch.Quantum.Renyi.Petz
