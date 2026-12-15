import FormalResearch.Quantum.PetzBlock

/-!
# Petz up-arrow entropy of an actual CNOT output

Use (IV.2) with α=1/m and the four blocks of (V.6), in the order
(X₂, X₁+X₂, B₁B₂). The traced-out system is X₂, not the parity.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def upK (m : ℕ) (T : Sq (ι ⊕ ι)) := ((marginal (root m T))^m).trace.re

def up (m : ℕ) (T : Sq (ι ⊕ ι)) := log (upK m T) / ((m:ℝ)-1)

def cnot (P Q : Sq ι) (R S : Sq κ) :=
  cq (cq (P ⊗ₖ R) (Q ⊗ₖ R)) (cq (Q ⊗ₖ S) (P ⊗ₖ S))

def cost (m : ℕ) (P Q : Sq ι) := ((root m P + root m Q)^m).trace.re

theorem up_formula (m : ℕ) (hm : 1 < m) (T : Sq (ι ⊕ ι)) :
    up m T = (1/(m:ℝ))/(1-1/(m:ℝ)) *
      log (((marginal (value (1/(m:ℝ)) T))^m).trace.re) := by
  have h : (1:ℝ) < m := by exact_mod_cast hm
  have n : (m:ℝ) - 1 ≠ 0 := by linarith
  have nz : 1 - 1/(m:ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mpr (by linarith)))
  unfold up upK root
  field_simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem cnot_pos (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hr : R.PosSemidef) (hs : S.PosSemidef) :
    (cnot P Q R S).PosSemidef :=
  cq_pos (cq_pos (hp.kronecker hr) (hq.kronecker hr))
    (cq_pos (hq.kronecker hs) (hp.kronecker hs))

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem cnot_marginal (P Q : Sq ι) (R S : Sq κ) :
    marginal (cnot P Q R S) = cq (xorZero P Q R S) (xorOne P Q R S) := by
  rw [cnot,cq_marginal,cq_add,xorZero,xorOne,add_comm (Q ⊗ₖ R)]

omit [DecidableEq ι] [DecidableEq κ] in
theorem cnot_trace (tp : (P+Q).trace = 1) (tr : (R+S).trace = 1) :
    (cnot P Q R S).trace = 1 := by
  change (cq _ _).trace = 1
  rw [cq_trace,← cq_marginal]
  change (marginal (cnot P Q R S)).trace = 1
  rw [cnot_marginal,cq_trace,xor_marginal,trace_kronecker,tp,tr,one_mul]

theorem cost_eq (m : ℕ) (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    upK m (cq P Q) = cost m P Q := by
  rw [upK,cq_root hp hq,cq_marginal,cost]

theorem cost_pos {m : ℕ} (hm : 0 < m) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (tp : (P+Q).trace = 1) : 0 < cost m P Q :=
  positive_power ((root_positive hp m).add (root_positive hq m)) (root_sum_ne hp hq tp hm) hm

theorem cnot_root (m : ℕ) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hr : R.PosSemidef) (hs : S.PosSemidef) :
    root m (cnot P Q R S) = cnot (root m P) (root m Q) (root m R) (root m S) := by
  rw [cnot,cq_root (cq_pos (hp.kronecker hr) (hq.kronecker hr))
      (cq_pos (hq.kronecker hs) (hp.kronecker hs)),
    cq_root (hp.kronecker hr) (hq.kronecker hr),
    cq_root (hq.kronecker hs) (hp.kronecker hs)]
  simp only [root,cnot,value_tensor hp hr,value_tensor hq hr,value_tensor hp hs,value_tensor hq hs]

theorem cnot_cost (m : ℕ) (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (hr : R.PosSemidef) (hs : S.PosSemidef) :
    upK m (cnot P Q R S) =
      ((xorZero (root m P) (root m Q) (root m R) (root m S))^m).trace.re +
      ((xorOne (root m P) (root m Q) (root m R) (root m S))^m).trace.re := by
  rw [upK,cnot_root m hp hq hr hs,cnot_marginal,cq_nat,cq_trace,trace_add,Complex.add_re]


end FormalResearch.Quantum.Renyi.Petz
