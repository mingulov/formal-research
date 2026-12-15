import FormalResearch.Quantum.PetzErasureCost

/-!
# CNOT cost on three orthogonal sectors

Split each trace power before evaluating it. The two revealing sectors
contribute linearly; only the common sector sees the partner's cost.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem kron_power (P : Sq ι) (R : Sq κ) (m : ℕ) :
    (P ⊗ₖ R)^m = (P^m) ⊗ₖ (R^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_kronecker_one]
  | succ m ih => rw [pow_succ,ih,← mul_kronecker_mul,pow_succ,pow_succ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem kron_real (p : P.PosSemidef) (R : Sq κ) :
    (P ⊗ₖ R).trace.re = P.trace.re * R.trace.re := by
  rw [trace_kronecker,← trace_real p.trace_nonneg]
  simp

variable {C : Sq ι}

theorem three_cost (h : OrthogonalStates A B C) (k : State R S) (hm : 0 < m) :
    ((xorZero (root m (A+C)) (root m (B+C)) (root m R) (root m S))^m).trace.re =
      A.trace.re*R.trace.re + B.trace.re*S.trace.re + C.trace.re*cost m R S := by
  obtain ⟨i,j,z,p,q,r⟩ := h
  let X := root m A ⊗ₖ root m R
  let Y := root m B ⊗ₖ root m S
  let W := root m C ⊗ₖ (root m R+root m S)
  have f : X.PosSemidef := (root_positive i _).kronecker (root_positive k.left _)
  have g : Y.PosSemidef := (root_positive j _).kronecker (root_positive k.right _)
  have w : W.PosSemidef := (root_positive z _).kronecker
    ((root_positive k.left _).add (root_positive k.right _))
  have a : X*Y = 0 := by
    unfold X Y
    rw [← mul_kronecker_mul,orth_root i j p hm,zero_kronecker]
  have b : (X+Y)*W = 0 := by
    unfold X Y W
    rw [Matrix.add_mul,← mul_kronecker_mul,← mul_kronecker_mul,orth_root i z q hm,
      orth_root j z r hm,zero_kronecker,zero_kronecker,add_zero]
  have e : xorZero (root m (A+C)) (root m (B+C)) (root m R) (root m S) = X+Y+W := by
    rw [xorZero,sum_root i z q hm,sum_root j z r hm,add_kronecker,add_kronecker]
    unfold X Y W
    rw [kronecker_add]
    abel
  rw [e,Six.orth_power b (perp_reverse (f.add g).isHermitian w.isHermitian b) hm,
    Six.orth_power a (perp_reverse f.isHermitian g.isHermitian a) hm,
    trace_add,trace_add,Complex.add_re,Complex.add_re]
  unfold X Y W
  rw [kron_power,kron_power,kron_power,root_power i hm,root_power j hm,root_power z hm,
    root_power k.left hm,root_power k.right hm,kron_real i,kron_real j,kron_real z]
  rfl

end FormalResearch.Quantum.Renyi.Petz
