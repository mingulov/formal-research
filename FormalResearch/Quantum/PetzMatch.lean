import FormalResearch.Quantum.PetzLift

/-!
# The scalar prices of matching inputs

All positivity statements are proved from the original trace-one
conditions; no assumption on a powered trace is needed.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {u : ℝ} {C D : Sq κ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem State.parity (s : State P Q) (t : State R S) :
    State (xorZero P Q R S) (xorOne P Q R S) := by
  refine ⟨(s.left.kronecker t.left).add (s.right.kronecker t.right),
    (s.left.kronecker t.right).add (s.right.kronecker t.left),?_⟩
  rw [xor_marginal,trace_kronecker,s.norm,t.norm,one_mul]

theorem sum_sandwich (m : ℕ) (P Q : Sq ι) :
    sandwich m (P+Q) P + sandwich m (P+Q) Q = total m P Q := by
  simp only [total,sandwich,← Matrix.add_mul,← Matrix.mul_add]

theorem nonzero_branch (s : State A B) (hm : 0 < m) :
    sandwich m (A+B) A ≠ 0 ∨ sandwich m (A+B) B ≠ 0 := by
  by_contra! h
  have g := total_norm m hm s.left s.right s.norm
  rw [← sum_sandwich,h.1,h.2,zero_add,zero_pow hm.ne',trace_zero,Complex.zero_re] at g
  exact zero_ne_one g

theorem k_pos (s : State A B) (hm : 0 < m) : 0 < k m (cq A B) := by
  have a := sandwich_psd m (A+B) s.left
  have b := sandwich_psd m (A+B) s.right
  rw [k_blocks]
  rcases nonzero_branch s hm with i|i
  · exact add_pos_of_pos_of_nonneg (positive_power a i hm)
      (Complex.nonneg_iff.mp (b.pow m).trace_nonneg).1
  · exact add_pos_of_nonneg_of_pos (Complex.nonneg_iff.mp (a.pow m).trace_nonneg).1
      (positive_power b i hm)

theorem Match.down_cost (s : Match m P Q A B u) (hm : 0 < m) :
    k m (cq A B) = u^m := by
  rw [k_blocks,s.zero,s.one,smul_pow,smul_pow,root_power s.petz.left hm,
    root_power s.petz.right hm,trace_smul,trace_smul,Complex.smul_re,Complex.smul_re,
    ← smul_add,← Complex.add_re,← trace_add,s.petz.norm,Complex.one_re,smul_eq_mul,mul_one]

theorem Match.up_cost (s : Match m P Q A B u) (hm : 0 < m) :
    upK m (cq P Q) = 1/u^m := by
  have g := total_norm m hm s.down.left s.down.right s.down.norm
  rw [← sum_sandwich,s.zero,s.one,← smul_add,smul_pow,trace_smul,Complex.smul_re,
    smul_eq_mul] at g
  rw [cost_eq m s.petz.left s.petz.right,eq_div_iff (pow_ne_zero _ s.pos.ne'),mul_comm]
  exact g

theorem Match.entropy_eq (s : Match m P Q A B u) (hm : 0 < m) :
    up m (cq P Q) = entropy m (cq A B) := by
  rw [up,s.up_cost hm,one_div,Real.log_inv,entropy,s.down_cost hm,← neg_sub (m:ℝ) 1,
    div_neg_eq_neg_div,neg_div]


end FormalResearch.Quantum.Renyi.Petz
