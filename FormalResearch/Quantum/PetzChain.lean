import FormalResearch.Quantum.PetzMatch

/-!
# The reciprocal-order chain rule on the literal CNOT state

The merged trace is checked before any logarithms. A Match can be
constructed starting from either input entropy convention.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {u v : ℝ} {C D : Sq κ}

theorem sand_tensor_sum (m : ℕ) (ha : A.PosSemidef) (hn : N.PosSemidef)
    (P Q : Sq ι) (R S : Sq κ) :
    sandwich m (A ⊗ₖ N) (P ⊗ₖ R + Q ⊗ₖ S) =
      sandwich m A P ⊗ₖ sandwich m N R + sandwich m A Q ⊗ₖ sandwich m N S := by
  rw [← sandwich_tensor m ha hn,← sandwich_tensor m ha hn,sandwich,sandwich,sandwich,
    Matrix.mul_add,Matrix.add_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem scalars (u v : ℝ) (P : Sq ι) (R : Sq κ) :
    (u • P) ⊗ₖ (v • R) = (u*v) • (P ⊗ₖ R) := by
  ext i j
  simp only [kroneckerMap_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem Match.combined_cost (s : Match m P Q A B u) (t : Match m R S C D v) :
    k m (cq (xorZero A B C D) (xorOne A B C D)) = (u*v)^m * upK m (cnot P Q R S) := by
  have a := s.down.left.add s.down.right
  have b := t.down.left.add t.down.right
  rw [k_blocks,xor_marginal,xorZero,xorOne,sand_tensor_sum m a b,sand_tensor_sum m a b,
    s.zero,s.one,t.zero,t.one,scalars,scalars,scalars,scalars,← smul_add,← smul_add,
    smul_pow,smul_pow,trace_smul,trace_smul,Complex.smul_re,Complex.smul_re,
    cnot_cost m s.petz.left s.petz.right t.petz.left t.petz.right,mul_add]
  rfl

theorem Match.chain (s : Match m P Q A B u) (t : Match m R S C D v) (hm : 0 < m) :
    up m (cq P Q) + up m (cq R S) =
      up m (cnot P Q R S) + entropy m (cq (xorZero A B C D) (xorOne A B C D)) := by
  have i := s.pos
  have j := t.pos
  have nz : 0 < upK m (cnot P Q R S) := by
    have e := k_pos (s.down.parity t.down) hm
    rw [s.combined_cost t] at e
    exact pos_of_mul_pos_right e (by positivity)
  rw [s.entropy_eq hm,t.entropy_eq hm,entropy,entropy,entropy,up,
    s.down_cost hm,t.down_cost hm,s.combined_cost t,mul_pow,
    Real.log_mul (by positivity) nz.ne',Real.log_mul (by positivity) (by positivity),
    ← neg_sub (m:ℝ) 1,div_neg_eq_neg_div,div_neg_eq_neg_div,div_neg_eq_neg_div]
  ring

theorem inverse_chain (s : State P Q) (t : State R S) (hm : 1 < m) :
    let (A,B) := lifted m P Q
    let (C,D) := lifted m R S
    State A B ∧ State C D ∧
    up m (cq P Q) = entropy m (cq A B) ∧ up m (cq R S) = entropy m (cq C D) ∧
    up m (cq P Q) + up m (cq R S) =
      up m (cnot P Q R S) + entropy m (cq (xorZero A B C D) (xorOne A B C D)) := by
  have n : 0 < m := by omega
  have a := lifted_match n s
  have b := lifted_match n t
  exact ⟨a.down,b.down,a.entropy_eq n,b.entropy_eq n,a.chain b n⟩


end FormalResearch.Quantum.Renyi.Petz
