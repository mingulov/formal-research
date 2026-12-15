import FormalResearch.Quantum.PetzInverse
import FormalResearch.Quantum.LowerMatrix

/-!
# A fair input need not remain fair under (V.8)

This is a warning about the priors in a direct application of the
chain rule, not a counterexample to an information-combining bound.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


omit [Fintype ι] [DecidableEq ι] in
theorem cq_scale (t : ℝ) (P Q : Sq ι) : t • cq P Q = cq (t • P) (t • Q) := by
  ext i j
  cases i <;> cases j <;> simp [cq]

theorem hgt_V_8 (m : ℕ) (P Q : Sq ι) :
    let T := cq P Q
    let W := value (exponent m) (marginal T)
    let X := (cq W W * T * cq W W)^m
    cq (tilted m P Q).1 (tilted m P Q).2 = (1/X.trace.re) • X := by
  dsimp only [tilted,k]
  rw [cq_marginal,cq_mul,cq_mul,cq_nat,cq_scale]
  rfl

open FormalResearch.Quantum.Renyi.Lower

theorem scalar_tilt {x : ℝ} (a : 0 ≤ x) (y : ℝ) :
    (x ^ exponent 4 * y * x ^ exponent 4)^4 = y^4 / x^3 := by
  have g : (x ^ exponent 4)^8 = (x^3)⁻¹ := by
    rw [← Real.rpow_mul_natCast a,show exponent 4*(↑(8:ℕ):ℝ) = -(↑(3:ℕ):ℝ) by
      norm_num [exponent],Real.rpow_neg a,Real.rpow_natCast]
  rw [div_eq_mul_inv,← g]
  ring

theorem diag_tilt {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c d : ℝ) :
    sandwich 4 (mat x 0 0 y) (mat c 0 0 d) ^ 4 = mat (c^4/x^3) 0 0 (d^4/y^3) := by
  rw [sandwich,mat_value a b,mat_mul,mat_mul,
    show (4:ℕ) = 2*2 by decide,pow_mul,sq,sq,mat_mul,mat_mul,
    ← scalar_tilt a c,← scalar_tilt b d]
  congr 1 <;> ring

def exampleP := mat (1/2) 0 0 0
def exampleQ := mat (1/4) 0 0 (1/4)

theorem fair_prior_control :
    State exampleP exampleQ ∧ exampleP.trace = 1/2 ∧ exampleQ.trace = 1/2 ∧
    (tilted 4 exampleP exampleQ).1.trace = 4/11 ∧
    (tilted 4 exampleP exampleQ).2.trace = 7/11 ∧
    (tilted 4 exampleP exampleQ).1.trace ≠ (tilted 4 exampleP exampleQ).2.trace := by
  have t : State exampleP exampleQ :=
    ⟨mat_psd (by norm_num) (by norm_num),mat_psd (by norm_num) (by norm_num),
      by norm_num [exampleP,exampleQ,mat_add,mat_trace]⟩
  refine ⟨t,by norm_num [exampleP,mat_trace],by norm_num [exampleQ,mat_trace],?_⟩
  have g : exampleP + exampleQ = mat (3/4) 0 0 (1/4) := by
    norm_num [exampleP,exampleQ,mat_add]
  dsimp only [tilted]
  rw [k_blocks,g,exampleP,exampleQ,diag_tilt (by norm_num) (by norm_num),
    diag_tilt (by norm_num) (by norm_num)]
  norm_num [mat_trace,mat_smul]


end FormalResearch.Quantum.Renyi.Petz
