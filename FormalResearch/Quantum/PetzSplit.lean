import FormalResearch.Quantum.PetzDirect

/-!
# Distributing a direct sum over a tensor factor

Reindex by the explicit bijection (ι ⊕ κ) × μ ≃ (ι × μ) ⊕ (κ × μ).
Trace powers are invariant under this reindexing.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem reindexed_trace (A : Sq ι) (e : κ ≃ ι) (m : ℕ) :
    ((A.submatrix e e)^m).trace = (A^m).trace := by
  have p : (A.submatrix e e)^m = (A^m).submatrix e e := by
    induction m with
    | zero => rw [pow_zero,pow_zero,submatrix_one_equiv]
    | succ m ih => rw [pow_succ,ih,submatrix_mul_equiv,pow_succ]
  rw [p]
  exact Equiv.sum_comp e (fun i => (A^m) i i)

variable {μ : Type} [Fintype μ] [DecidableEq μ]

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ] [Fintype μ] in
theorem direct_tensor (P : Sq ι) (R : Sq κ) (T : Sq μ) :
    direct P R ⊗ₖ T =
      (direct (P ⊗ₖ T) (R ⊗ₖ T)).submatrix (Equiv.sumProdDistrib ι κ μ) (Equiv.sumProdDistrib ι κ μ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  cases i <;> cases k <;> simp [direct,Equiv.sumProdDistrib]

theorem split_tensor (P Q : Sq ι) (R S : Sq κ) (T U : Sq μ) (m : ℕ) :
    ((direct P R ⊗ₖ T + direct Q S ⊗ₖ U)^m).trace.re =
      ((P ⊗ₖ T + Q ⊗ₖ U)^m).trace.re + ((R ⊗ₖ T + S ⊗ₖ U)^m).trace.re := by
  let e := Equiv.sumProdDistrib ι κ μ
  have t (X Y : Sq (ι × μ ⊕ κ × μ)) : X.submatrix e e + Y.submatrix e e = (X+Y).submatrix e e := rfl
  rw [direct_tensor,direct_tensor, t,direct_add,reindexed_trace,
    direct_pow,direct_trace,Complex.add_re]

end FormalResearch.Quantum.Renyi.Petz
