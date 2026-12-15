import FormalResearch.Quantum.LowerTests

/-!
# Two-dimensional models for both equality families

Use small explicit real matrices embedded into the same complex
quantum entropy. The diagonal functional calculus also works when
one or both diagonal entries vanish.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def mat (a b c d : ℝ) : Sq (Fin 2) := !![(a:ℂ),b;c,d]

theorem mat_mul (a b c d r s t z : ℝ) :
    mat a b c d * mat r s t z =
      mat (a*r+b*t) (a*s+b*z) (c*r+d*t) (c*s+d*z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,Matrix.mul_apply,Fin.sum_univ_two]

theorem mat_add (a b c d r s t z : ℝ) :
    mat a b c d + mat r s t z = mat (a+r) (b+s) (c+t) (d+z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_sub (a b c d r s t z : ℝ) :
    mat a b c d - mat r s t z = mat (a-r) (b-s) (c-t) (d-z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_smul (t a b c d : ℝ) :
    t • mat a b c d = mat (t*a) (t*b) (t*c) (t*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,Complex.real_smul]

theorem mat_trace (a b c d : ℝ) :
    (mat a b c d).trace = ((a+d:ℝ):ℂ) := by
  simp [mat,trace_fin_two]

theorem mat_outer (a b : ℝ) :
    vecMulVec ![(a:ℂ),b] (star ![(a:ℂ),b]) = mat (a^2) (a*b) (a*b) (b^2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,vecMulVec,sq,mul_comm]

theorem mat_diagonal (a b : ℝ) :
    mat a 0 0 b = diagonal (fun i : Fin 2 => (![a,b] i:ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,diagonal]

theorem mat_psd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (mat a 0 0 b).PosSemidef := by
  rw [mat_diagonal,posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> simp [Complex.nonneg_iff,ha,hb]

theorem mat_value {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    value t (mat a 0 0 b) = mat (a^t) 0 0 (b^t) := by
  have e := intertwine (mat_psd ha hb).isHermitian 1 ![a,b]
    (by rw [Matrix.mul_one,Matrix.one_mul,mat_diagonal]) (fun x => x^t)
  rw [Matrix.mul_one,Matrix.one_mul] at e
  rw [value,e,mat_diagonal]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem mat_scale {a : ℝ} (ha : 0 ≤ a) :
    a^4 * ((a^4)^(exponent 4))^2 = a := by
  rcases ha.eq_or_lt with q|q
  · rw [← q]
    norm_num
  rw [← Real.rpow_natCast_mul ha,← Real.rpow_mul_natCast ha]
  conv_lhs => lhs; rw [← Real.rpow_natCast]
  rw [← Real.rpow_add q,show (↑(4:ℕ):ℝ) + (↑(4:ℕ)*exponent 4)*↑(2:ℕ) = 1 by
    norm_num [exponent],Real.rpow_one]

/-- A fair source described by its two normalized branch states. -/
structure Fair (P Q : Sq ι) : Prop where
  left : P.PosSemidef
  right : Q.PosSemidef
  lt : P.trace = 1
  rt : Q.trace = 1

def half (P : Sq ι) := (1/2:ℝ) • P

omit [DecidableEq ι]

theorem Fair.hp (s : Fair P Q) : (half P).PosSemidef := s.left.smul (by norm_num)
theorem Fair.hq (s : Fair P Q) : (half Q).PosSemidef := s.right.smul (by norm_num)
theorem Fair.tr (s : Fair P Q) : (half P+half Q).trace = 1 := fair_trace s.lt s.rt

end FormalResearch.Quantum.Renyi.Lower
