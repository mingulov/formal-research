import FormalResearch.Quantum.PetzPositive

/-!
# Powers of genuine classical–quantum states

The fractional power of the full direct sum is evaluated in a paired
eigenbasis. Either block may have a kernel, or be zero.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


omit [DecidableEq ι] in
theorem cq_mul (P Q A B : Sq ι) : cq P Q * cq A B = cq (P*A) (Q*B) := by
  simp [cq,fromBlocks_multiply]

omit [Fintype ι] [DecidableEq ι] in
theorem cq_add (P Q A B : Sq ι) : cq P Q + cq A B = cq (P+A) (Q+B) := by
  simp [cq,fromBlocks_add]

omit [Fintype ι] in
theorem cq_one : cq (1 : Sq ι) 1 = 1 := by
  ext i j
  cases i <;> cases j <;> simp [cq,Matrix.one_apply]

theorem cq_nat (P Q : Sq ι) (m : ℕ) : cq P Q ^ m = cq (P^m) (Q^m) := by
  induction m with
  | zero => simp [cq_one]
  | succ m ih => rw [pow_succ,ih,cq_mul,pow_succ,pow_succ]

omit [Fintype ι] in
theorem cq_diag (f : ℝ → ℝ) (u v : ι → ℝ) :
    cq (diagonal (fun i => (f (u i):ℂ))) (diagonal (fun i => (f (v i):ℂ))) =
      diagonal (fun i => (f (Sum.elim u v i):ℂ)) := by
  rw [cq,fromBlocks_diagonal]
  congr 1
  funext i
  cases i <;> rfl

theorem cq_action (hp : P.PosSemidef) (hq : Q.PosSemidef) (f : ℝ → ℝ) :
    cfc f (cq P Q) = cq (cfc f P) (cfc f Q) := by
  let U : Sq ι := hp.isHermitian.eigenvectorUnitary
  let V : Sq ι := hq.isHermitian.eigenvectorUnitary
  let u := hp.isHermitian.eigenvalues
  let v := hq.isHermitian.eigenvalues
  have ep : P * U = U * diagonal (fun i => (u i:ℂ)) := eigen_action hp.isHermitian
  have eq : Q * V = V * diagonal (fun i => (v i:ℂ)) := eigen_action hq.isHermitian
  have g : cq P Q * cq U V = cq U V * diagonal (fun i => ((Sum.elim u v i:ℝ):ℂ)) := by
    rw [cq_mul,ep,eq,← cq_mul]
    exact congrArg (fun M => cq U V * M) (cq_diag id u v)
  have a : cfc f (cq P Q) * cq U V = cq (cfc f P) (cfc f Q) * cq U V := by
    rw [intertwine (cq_pos hp hq).isHermitian _ _ g f,← cq_diag,cq_mul,cq_mul]
    exact congrArg₂ cq (spectral_action hp.isHermitian f).symm
      (spectral_action hq.isHermitian f).symm
  have b : U*Uᴴ = 1 := Unitary.coe_mul_star_self hp.isHermitian.eigenvectorUnitary
  have c : V*Vᴴ = 1 := Unitary.coe_mul_star_self hq.isHermitian.eigenvectorUnitary
  have d := congrArg (fun M => M*cq Uᴴ Vᴴ) a
  simpa only [Matrix.mul_assoc,cq_mul,b,c,cq_one,Matrix.mul_one] using d

theorem cq_root (hp : P.PosSemidef) (hq : Q.PosSemidef) (m : ℕ) :
    root m (cq P Q) = cq (root m P) (root m Q) := cq_action hp hq _


end FormalResearch.Quantum.Renyi.Petz
