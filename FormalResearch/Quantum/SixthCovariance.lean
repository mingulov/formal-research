import FormalResearch.Quantum.SixthOrder

/-!
# A positive change of basis for the sixth-order covariance

All entries in the residual 6×6 coefficient matrix are strictly
positive. The leading product retained separately detects strictness.
The matrix is a rational certificate checked by an exact ring identity.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

def sixResidual (A B : Sq ι) (N E : Sq κ) :=
  g₁ A B * (1368*g₁ N E + 873*g₂ N E + 477*g₃ N E + 486*g₄ N E + 456*g₅ N E + 1098*g₆ N E) +
  g₂ A B * (873*g₁ N E + 978*g₂ N E + 372*g₃ N E + 546*g₄ N E + 291*g₅ N E + 903*g₆ N E) +
  g₃ A B * (477*g₁ N E + 372*g₂ N E + 1878*g₃ N E + 1254*g₄ N E + 159*g₅ N E + 2247*g₆ N E) +
  g₄ A B * (486*g₁ N E + 546*g₂ N E + 1254*g₃ N E + 2022*g₄ N E + 162*g₅ N E + 2346*g₆ N E) +
  g₅ A B * (456*g₁ N E + 291*g₂ N E + 159*g₃ N E + 162*g₄ N E + 927*g₅ N E + 366*g₆ N E) +
  g₆ A B * (1098*g₁ N E + 903*g₂ N E + 2247*g₃ N E + 2346*g₄ N E + 366*g₅ N E + 4203*g₆ N E)

def sixGap (A B : Sq ι) (N E : Sq κ) :=
  150*spanSix A B*spanSix N E + sixResidual A B N E

theorem pos6 {a b c d e f : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ c)
    (x : 0 ≤ d) (y : 0 ≤ e) (z : 0 ≤ f) : 0 ≤ a+b+c+d+e+f :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg p q) r) x) y) z

theorem Cone.residual_nonneg (s : Cone A B) (t : Cone N E) :
    0 ≤ sixResidual A B N E := by
  have row (m n o p q r : ℝ) (a : 0 ≤ m) (b : 0 ≤ n) (c : 0 ≤ o)
      (d : 0 ≤ p) (e : 0 ≤ q) (f : 0 ≤ r) :
      0 ≤ m*g₁ N E + n*g₂ N E + o*g₃ N E + p*g₄ N E + q*g₅ N E + r*g₆ N E :=
    pos6 (mul_nonneg a t.a) (mul_nonneg b t.b) (mul_nonneg c t.c)
      (mul_nonneg d t.d) (mul_nonneg e t.e) (mul_nonneg f t.f)
  unfold sixResidual
  refine pos6 (mul_nonneg s.a ?_) (mul_nonneg s.b ?_) (mul_nonneg s.c ?_)
    (mul_nonneg s.d ?_) (mul_nonneg s.e ?_) (mul_nonneg s.f ?_) <;>
    apply row <;> norm_num

theorem Cone.sixGap_lower (s : Cone A B) (t : Cone N E) :
    150*spanSix A B*spanSix N E ≤ sixGap A B N E :=
  le_add_of_nonneg_right (s.residual_nonneg t)

theorem Cone.sixGap_nonneg (s : Cone A B) (t : Cone N E) :
    0 ≤ sixGap A B N E :=
  le_trans (mul_nonneg (mul_nonneg (by norm_num) s.span_nonneg) t.span_nonneg)
    (s.sixGap_lower t)

theorem Cone.equal (s : Cone A B) (h : spanSix A B = 0) :
    g₁ A B = 0 ∧ g₂ A B = 0 ∧ g₃ A B = 0 ∧
    g₄ A B = 0 ∧ g₅ A B = 0 ∧ g₆ A B = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith [span_identity A B,s.a,s.b,s.c,s.d,s.e,s.f]

theorem Cone.sixGap_zero (s : Cone A B) (t : Cone N E) :
    sixGap A B N E = 0 ↔ spanSix A B = 0 ∨ spanSix N E = 0 := by
  constructor
  · intro h
    by_contra! ne
    have a := lt_of_le_of_ne s.span_nonneg (Ne.symm ne.1)
    have b := lt_of_le_of_ne t.span_nonneg (Ne.symm ne.2)
    exact (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) a) b)
      (s.sixGap_lower t)).ne' h
  rintro (h|h)
  · obtain ⟨a,b,c,d,e,f⟩ := s.equal h
    simp [sixGap,sixResidual,h,a,b,c,d,e,f]
  · obtain ⟨a,b,c,d,e,f⟩ := t.equal h
    simp [sixGap,sixResidual,h,a,b,c,d,e,f]

end

end FormalResearch.Quantum.Renyi
