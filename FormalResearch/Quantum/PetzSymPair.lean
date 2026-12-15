import FormalResearch.Quantum.PetzSmall

/-!
# Joint symmetric Petz cost

With fair branches proportional to powered crossover probabilities,
the two joint costs reduce to a single scalar convolution.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem scale_cnot (x y : ℝ) (P Q : Sq ι) (R S : Sq κ) (m : ℕ) :
    ((xorZero (x • P) (x • Q) (y • R) (y • S))^m).trace.re +
      ((xorOne (x • P) (x • Q) (y • R) (y • S))^m).trace.re =
    (x^m*y^m) * (((xorZero P Q R S)^m).trace.re + ((xorOne P Q R S)^m).trace.re) := by
  simp only [xorZero,xorOne,smul_kronecker,kronecker_smul,← smul_add,smul_pow,
    trace_smul,Complex.smul_re,smul_eq_mul]
  ring

theorem conv_id (r s : ℝ) : r*s+(1-r)*(1-s) = 1-conv r s := by unfold conv; ring

theorem bsc_product (r s : ℝ) (m : ℕ) :
    ((xorZero (bsc₀ r) (bsc₁ r) (bsc₀ s) (bsc₁ s))^m).trace.re +
      ((xorOne (bsc₀ r) (bsc₁ r) (bsc₀ s) (bsc₁ s))^m).trace.re = 4*z m (conv r s) := by
  simp only [xorZero,xorOne,bsc₀,bsc₁,mat_diagonal,diagonal_kronecker_diagonal,
    diagonal_add,diagonal_pow,trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two,Pi.pow_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,← Complex.ofReal_mul,
    ← Complex.ofReal_add,← Complex.ofReal_pow,Complex.ofReal_re]
  rw [z,← conv_id,conv]
  ring

theorem symmetric_joint (a : 0 ≤ r) (b : r ≤ 1/2) (c : 0 ≤ s) (d : s ≤ 1/2)
    (hm : 0 < m) :
    upK m (cnot (sym₀ m r) (sym₁ m r) (sym₀ m s) (sym₁ m s)) =
      z m (conv r s) / (z m r*z m s) := by
  have t := z_pos a b m
  have v := z_pos c d m
  have h := (sym_fair a b m).1
  have k := (sym_fair c d m).1
  obtain ⟨p,q⟩ := sym_root a b hm
  obtain ⟨u,w⟩ := sym_root c d hm
  rw [cnot_cost m h.left h.right k.left k.right,p,q,u,w,scale_cnot,
    weight_power (by positivity) hm,weight_power (by positivity) hm,bsc_product]
  field_simp
  ring

end FormalResearch.Quantum.Renyi.Petz
