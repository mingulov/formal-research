import FormalResearch.Quantum.SixthGram

/-!
# Cauchy inequalities for real trace pairings

The proof of the order-four lower bound uses three applications
of Cauchy. Both weights in the mixed pairing are allowed to be
singular, and the trial matrices need not be Hermitian.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

theorem quadratic_cs {a b k : ℝ} (h : ∀ s t : ℝ, 0 ≤ s^2*a + 2*s*t*k + t^2*b) :
    k^2 ≤ a*b := by
  have bnn : 0 ≤ b := by simpa using h 0 1
  rcases bnn.eq_or_lt with e|p
  · rw [← e,mul_zero]
    by_cases z : k = 0
    · simp [z]
    have q := h 1 (-(a+1)/(2*k))
    rw [← e] at q
    have r : 2*1*(-(a+1)/(2*k))*k = -(a+1) := by field_simp
    linarith
  have q := h b (-k)
  apply le_of_mul_le_mul_left _ p
  linarith

omit [DecidableEq ι] in
theorem cross_sym (hp : P.IsHermitian) (hq : Q.IsHermitian) (X Y : Sq ι) :
    (Yᴴ*P*X*Q).trace.re = (Xᴴ*P*Y*Q).trace.re := by
  have e : (Yᴴ*P*X*Q).trace = star (Xᴴ*P*Y*Q).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_conjTranspose,hp.eq,hq.eq,trace_mul_comm _ Q]
    simp only [Matrix.mul_assoc]
  rw [e]
  rfl

theorem weighted_cs (hp : P.PosSemidef) (hq : Q.PosSemidef) (X Y : Sq ι) :
    (Xᴴ*P*Y*Q).trace.re^2 ≤ (Xᴴ*P*X*Q).trace.re * (Yᴴ*P*Y*Q).trace.re := by
  apply quadratic_cs
  intro s t
  have a := cross_nonnegative hp hq (s • X+t • Y)
  simp only [crossGram,conjTranspose_add,conjTranspose_smul,star_trivial,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
    trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul,cross_sym hp.isHermitian hq.isHermitian X Y] at a
  linarith

theorem cs (X Y : Sq ι) :
    (Xᴴ*Y).trace.re^2 ≤ (Xᴴ*X).trace.re * (Yᴴ*Y).trace.re := by
  simpa only [Matrix.mul_one] using weighted_cs (P := 1) (Q := 1)
    Matrix.PosSemidef.one Matrix.PosSemidef.one X Y

end FormalResearch.Quantum.Renyi.Lower
