import FormalResearch.Quantum.LowerSixCurve
import FormalResearch.Quantum.LowerSixGram

/-!
# The smooth price envelope has a direct matrix proof

For h(t)=1+15m+15n+q, the two Gram tests imply m ≤ t
and t³ ≤ q. Neither inequality requires commutation.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m n q x y t : ℝ}

omit [DecidableEq ι] in
theorem aggregate (A B : Sq ι) :
    six A B = 15*second A B + 15*fourth A B + sixQ A B := by
  unfold six second fourth
  ring

theorem price_bound (ha : A.IsHermitian) (hb : B.IsHermitian)
    (norm : (A^6).trace.re = 1) (c : Cone A B) : 1+six A B ≤ 32 := by
  obtain ⟨a,b⟩ := spread_nn ha hb
  obtain ⟨i,j,k,l,_,_⟩ := c
  have t := price_test ha hb
  simp only [pow_succ,pow_zero,Matrix.one_mul] at norm
  unfold g₁ at i
  unfold g₂ at j
  unfold g₃ at k
  unfold g₄ at l
  unfold six
  linarith

theorem sandwich (t0 : 0 ≤ t) (e : h t = 1+15*m+15*n+q)
    (a : 0 ≤ n-2*t*m+t^2) (b : 0 ≤ q-2*t*n+t^2*m) :
    m ≤ t ∧ t^3 ≤ q := by
  unfold h at e
  have d : 0 < 15+30*t+3*t^2 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ d
    linarith [mul_nonneg (show 0 ≤ 15+2*t by positivity) a]
  · apply le_of_mul_le_mul_left _ d
    linarith [mul_nonneg (show 0 ≤ 15*t*(2+t) by positivity) a,
      mul_nonneg (show 0 ≤ 15+30*t by positivity) b,
      congrArg (fun w => t^2*w) e]

theorem envelope (ha : A.IsHermitian) (hb : B.IsHermitian)
    (norm : (A^6).trace.re = 1) (t0 : 0 ≤ t) (eq : h t = 1+six A B) :
    second A B ≤ t ∧ t^3 ≤ sixQ A B := by
  have a := even_identity ha hb t
  have b := odd_identity ha hb t
  obtain ⟨i,j⟩ := errors_nn ha hb
  rw [norm] at a
  rw [aggregate] at eq
  apply sandwich (n := fourth A B) t0 (by linarith)
  · linarith [(gram_nonneg (evenCubic A B t)).1,
      mul_nonneg (show 0 ≤ 3*t by positivity) i]
  · linarith [(gram_nonneg (oddCubic A B t)).1,
      mul_nonneg (show 0 ≤ 3*t by positivity) j, mul_nonneg (sq_nonneg t) i]

theorem attenuation (x0 : 0 ≤ x) (x1 : x ≤ 1) (e : h t = 1+15*m+15*n+q)
    (a : m ≤ t) (b : t^3 ≤ q) :
    1+15*m*x+15*n*x^2+q*x^3 ≤ h (t*x) := by
  unfold h at *
  linarith only [mul_nonneg (show 0 ≤ x*(1-x) from mul_nonneg x0 (by linarith))
    (show 0 ≤ 15*(t-m)+x*(q-t^3) from add_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr a)) (mul_nonneg x0 (sub_nonneg.mpr b))),
    congrArg (fun w => w*x^2) e]


end FormalResearch.Quantum.Renyi.Lower.Six
