import FormalResearch.Quantum.PetzSmall

/-!
# Transporting a swapping symmetry back to sandwiched states

The involution interchanges the Petz roots and commutes with their
sum. Thus the inverse tilt also preserves fairness on this subclass.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem functional_swap {X : Sq ι} (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (b : X*P = Q*X) (f : ℝ → ℝ) : X*cfc f P = cfc f Q*X := by
  let V : Sq ι := hp.eigenvectorUnitary
  have v : V*Vᴴ = 1 := Unitary.coe_mul_star_self hp.eigenvectorUnitary
  have e : Q*(X*V) = X*V*diagonal (fun i => (hp.eigenvalues i:ℂ)) := by
    rw [← Matrix.mul_assoc,← b,Matrix.mul_assoc,show P*V = _ from eigen_action hp,
      ← Matrix.mul_assoc]
  have g : X*cfc f P*V = cfc f Q*X*V := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc (cfc f Q),intertwine hq (X*V) _ e f,
      show cfc f P*V = _ from spectral_action hp f,← Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc,v,Matrix.mul_one] using congrArg (fun Z => Z*Vᴴ) g

theorem Swaps.rescaled (g : Swaps P Q) (h : State P Q) (m : ℕ) (u : ℝ) :
    Swaps (u • root m P) (u • root m Q) := by
  obtain ⟨X,a,b⟩ := g
  refine ⟨X,a,?_⟩
  rw [Matrix.mul_smul,Matrix.smul_mul,root,root,value,value,
    functional_swap h.left.isHermitian h.right.isHermitian b]

theorem Swaps.liftBlock (g : Swaps P Q) (m : ℕ) :
    Swaps (liftBlock m (P+Q) P) (liftBlock m (P+Q) Q) := by
  obtain ⟨X,a,b⟩ := g
  have c : X*Q = P*X := by
    calc
      _ = X*Q*(X*X) := by rw [a,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc X Q,← b,← Matrix.mul_assoc,a,Matrix.one_mul]
  have e : Commute (P+Q) X := by
    show (P+Q)*X = X*(P+Q)
    rw [Matrix.add_mul,Matrix.mul_add,b,c,add_comm]
  have d : Commute (value (shift m) (P+Q)) X := e.cfc_real _
  refine ⟨X,a,?_⟩
  rw [Petz.liftBlock,Petz.liftBlock,← Matrix.mul_assoc,← Matrix.mul_assoc,d.symm.eq,
    Matrix.mul_assoc _ X P,b,← Matrix.mul_assoc,Matrix.mul_assoc _ X,d.symm.eq,
    ← Matrix.mul_assoc]

theorem Swaps.lifted (g : Swaps P Q) (h : State P Q) (m : ℕ) :
    Swaps (lifted m P Q).1 (lifted m P Q).2 :=
  (g.rescaled h m (weight m (cost m P Q))).liftBlock m

theorem Swaps.fair (g : Swaps P Q) (h : State P Q) : FairBit P Q := by
  obtain ⟨X,a,b⟩ := g
  have e := h.norm
  rw [trace_add,conjugate_trace a b] at e
  have k : Q.trace = 1/2 := by linear_combination e/2
  exact ⟨h,(conjugate_trace a b).trans k,k⟩

end FormalResearch.Quantum.Renyi.Petz
