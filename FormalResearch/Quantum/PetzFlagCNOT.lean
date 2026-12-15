import FormalResearch.Quantum.PetzSplit
import FormalResearch.Quantum.PetzFlag

/-!
# Affine Petz CNOT cost under a local flag

The second experiment is left unchanged. Only the flag on the first
side is revealed. The CNOT cost is affine in the same weight.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


variable {μ : Type} [Fintype μ] [DecidableEq μ] {T U : Sq μ}

theorem flag_cnot (a : 0 ≤ r) (b : r ≤ 1) (h : State P Q)
    (g : State R S) (f : State T U) (hm : 0 < m) :
    upK m (cnot (flag r P R) (flag r Q S) T U) =
      r*upK m (cnot P Q T U) + (1-r)*upK m (cnot R S T U) := by
  rw [cnot_cost m (flag_pos a b h.left g.left) (flag_pos a b h.right g.right) f.left f.right,
    cnot_cost m h.left h.right f.left f.right,cnot_cost m g.left g.right f.left f.right,
    flag_root a b h.left g.left hm,flag_root a b h.right g.right hm]
  simp only [xorZero,xorOne,split_tensor,smul_kronecker,← smul_add,smul_pow,
    scalar_root a hm,scalar_root (sub_nonneg.mpr b) hm,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

end FormalResearch.Quantum.Renyi.Petz
