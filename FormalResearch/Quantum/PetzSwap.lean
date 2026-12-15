import FormalResearch.Quantum.PetzUpper
import FormalResearch.Quantum.LowerSharp
import FormalResearch.Quantum.LowerFiveSharp

/-!
# A sufficient symmetry for preserving fair priors

The powered channel need not preserve equal probabilities in general.
The symmetric qubit models are exchanged by an involution, which does.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

def Swaps (P Q : Sq ι) := ∃ X : Sq ι, X*X = 1 ∧ X*P = Q*X

variable {m : ℕ} {X : Sq ι}

theorem conjugate_trace (a : X*X = 1) (b : X*P = Q*X) :
    P.trace = Q.trace := by
  calc
    _ = (X*P*X).trace := by rw [trace_mul_cycle,a,Matrix.one_mul]
    _ = _ := by rw [b,Matrix.mul_assoc,a,Matrix.mul_one]

theorem Swaps.transport (g : Swaps P Q) (m : ℕ) :
    Swaps (tilted m P Q).1 (tilted m P Q).2 := by
  obtain ⟨X,a,b⟩ := g
  have c : X*Q = P*X := by
    calc
      _ = X*Q*(X*X) := by rw [a,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc X Q,← b,← Matrix.mul_assoc,a,Matrix.one_mul]
  have e : Commute (P+Q) X := by
    show (P+Q)*X = X*(P+Q)
    rw [Matrix.add_mul,Matrix.mul_add,b,c,add_comm]
  have d : Commute (value (exponent m) (P+Q)) X := e.cfc_real _
  have f : SemiconjBy X (sandwich m (P+Q) P) (sandwich m (P+Q) Q) := by
    rw [SemiconjBy,sandwich,sandwich,← Matrix.mul_assoc,← Matrix.mul_assoc,d.symm.eq,
      Matrix.mul_assoc _ X P,b,← Matrix.mul_assoc,Matrix.mul_assoc _ X,d.symm.eq,
      ← Matrix.mul_assoc]
  refine ⟨X,a,?_⟩
  dsimp only [tilted]
  rw [Matrix.mul_smul,Matrix.smul_mul,(f.pow_right m).eq]

theorem fair_tilt (s : State P Q) (g : Swaps P Q) (hm : 0 < m) :
    (tilted m P Q).1.trace = 1/2 ∧ (tilted m P Q).2.trace = 1/2 := by
  obtain ⟨X,a,b⟩ := g.transport m
  have e := (tilted_state s hm).norm
  rw [trace_add,conjugate_trace a b] at e
  have k : (tilted m P Q).2.trace = 1/2 := by linear_combination e/2
  exact ⟨(conjugate_trace a b).trans k,k⟩

theorem flip_swap (r : ℝ) : Swaps (half (bsc₀ r)) (half (bsc₁ r)) := by
  refine ⟨mat 0 1 1 0,?_,?_⟩
  · rw [mat_mul]
    norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  · rw [half,half,bsc₀,bsc₁,Matrix.mul_smul,Matrix.smul_mul,mat_mul,mat_mul]
    simp

theorem phase_swap (a b : ℝ) :
    Swaps (half (mat (a^2) (a*b) (a*b) (b^2))) (half (mat (a^2) (a*(-b)) (a*(-b)) ((-b)^2))) := by
  refine ⟨mat 1 0 0 (-1),?_,?_⟩
  · rw [mat_mul]
    norm_num
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
  · rw [half,half,Matrix.mul_smul,Matrix.smul_mul,mat_mul,mat_mul]
    simp

theorem pure_swap_four (a b : ℝ) : Swaps (half (psc₀ a b)) (half (psc₁ a b)) := by
  rw [psc₀,psc₁,mat_outer,mat_outer]
  exact phase_swap _ _

theorem pure_swap_five (a b : ℝ) : Swaps (half (Five.psc₀ a b)) (half (Five.psc₁ a b)) := by
  rw [Five.psc₀,Five.psc₁,mat_outer,mat_outer]
  exact phase_swap _ _


end FormalResearch.Quantum.Renyi.Petz
