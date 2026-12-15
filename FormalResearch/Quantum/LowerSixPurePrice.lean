import FormalResearch.Quantum.LowerSixPureShape

/-!
# Price of a fair pure input

A normalized rank-one branch has the same trace as the normalized total.
Its trace power is thus a scalar power, even at the endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem scale_trace (e : A*A = A.trace • A) (a : A.PosSemidef) :
    (A^6).trace.re = A.trace.re^6 := by
  have g : (A^6).trace = A.trace^6 := by
    norm_num [pow_succ,Matrix.smul_mul,e,trace_smul,smul_eq_mul]
    ring
  rw [g,← to_real a.trace_nonneg,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]

theorem pure_price (t : Fair P Q) (pa : PureState P) (pb : PureState Q) :
    price (half P) (half Q) = (total 6 (half P) (half Q)).trace.re^6 := by
  let A := total 6 (half P) (half Q)
  let B := bias 6 (half P) (half Q)
  let Z := value (exponent 6) (half P+half Q)
  have s := side t.hp t.hq t.tr
  have e : (Z*Z*P).trace = (Z*Z*Q).trace :=
    spectral_weights t.left t.right pa pb t.lt t.rt (fun x => x ^ exponent 6)
  obtain ⟨i,j⟩ := pure_combined P Q
  have g : (A+B).trace = (Z*Z*P).trace := by
    rw [show A+B = Z*P*Z from i,trace_mul_cycle]
  have f : (A-B).trace = (Z*Z*Q).trace := by
    rw [show A-B = Z*Q*Z from j,trace_mul_cycle]
  have h : (A+B).trace = (A-B).trace := g.trans (e.trans f.symm)
  have l : (A+B).trace.re = A.trace.re := by
    have r := congrArg Complex.re h
    simp only [trace_add,trace_sub,Complex.add_re,Complex.sub_re] at r ⊢
    linarith
  have r : mass A B = 2*price (half P) (half Q) := s.priceEq
  rw [mass,scale_trace (by rw [g,i]; exact pa.normalized Z) s.plus,
    scale_trace (by rw [f,j]; exact pb.normalized Z) s.minus,← h,l] at r
  change _ = A.trace.re^6
  linarith


end FormalResearch.Quantum.Renyi.Lower.Six
