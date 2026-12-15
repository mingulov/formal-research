import FormalResearch.Quantum.SeventhRigidity

/-!
# An entrywise nonnegative real block and a phase block

The chiral term has a negative sign before the imaginary product.
Cross the two opposite phase forms to retain that sign with
nonnegative coefficients.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι] [DecidableEq κ]

def sevenResidual (A B : Sq ι) (N E : Sq κ) :=
  r₁ A B * (112*r₁ N E + 144*r₂ N E + 16*r₃ N E + 160*r₄ N E + 96*r₅ N E + 48*r₆ N E + 0*r₇ N E) +
  r₂ A B * (144*r₁ N E + 288*r₂ N E + 0*r₃ N E + 0*r₄ N E + 0*r₅ N E + 0*r₆ N E + 0*r₇ N E) +
  r₃ A B * (16*r₁ N E + 0*r₂ N E + 38*r₃ N E + 38*r₄ N E + 30*r₅ N E + 24*r₆ N E + 2*r₇ N E) +
  r₄ A B * (160*r₁ N E + 0*r₂ N E + 38*r₃ N E + 902*r₄ N E + 462*r₅ N E + 312*r₆ N E + 146*r₇ N E) +
  r₅ A B * (96*r₁ N E + 0*r₂ N E + 30*r₃ N E + 462*r₄ N E + 270*r₅ N E + 144*r₆ N E + 66*r₇ N E) +
  r₆ A B * (48*r₁ N E + 0*r₂ N E + 24*r₃ N E + 312*r₄ N E + 144*r₅ N E + 216*r₆ N E + 96*r₇ N E) +
  r₇ A B * (0*r₁ N E + 0*r₂ N E + 2*r₃ N E + 146*r₄ N E + 66*r₅ N E + 96*r₆ N E + 94*r₇ N E)

def crossed (A B : Sq ι) (N E : Sq κ) :=
  (chiral A B + 4*sI A B)*(chiral N E - 4*sI N E) +
  (chiral A B - 4*sI A B)*(chiral N E + 4*sI N E)

def sevenGap (A B : Sq ι) (N E : Sq κ) :=
  16*spanSeven A B*spanSeven N E + (sevenResidual A B N E + 9*crossed A B N E)

theorem pos7 {a b c d e f g : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ c)
    (x : 0 ≤ d) (y : 0 ≤ e) (z : 0 ≤ f) (w : 0 ≤ g) : 0 ≤ a+b+c+d+e+f+g :=
  add_nonneg (pos6 p q r x y z) w

theorem Cone7.residual_nonneg (s : Cone7 A B) (t : Cone7 N E) :
    0 ≤ sevenResidual A B N E := by
  have row (m n o p q r u : ℝ) (a : 0 ≤ m) (b : 0 ≤ n) (c : 0 ≤ o)
      (d : 0 ≤ p) (e : 0 ≤ q) (f : 0 ≤ r) (g : 0 ≤ u) :
      0 ≤ m*r₁ N E + n*r₂ N E + o*r₃ N E + p*r₄ N E + q*r₅ N E + r*r₆ N E + u*r₇ N E :=
    pos7 (mul_nonneg a t.a) (mul_nonneg b t.b) (mul_nonneg c t.c)
      (mul_nonneg d t.d) (mul_nonneg e t.e) (mul_nonneg f t.f) (mul_nonneg g t.g)
  unfold sevenResidual
  refine pos7 (mul_nonneg s.a ?_) (mul_nonneg s.b ?_) (mul_nonneg s.c ?_)
    (mul_nonneg s.d ?_) (mul_nonneg s.e ?_) (mul_nonneg s.f ?_) (mul_nonneg s.g ?_) <;>
    apply row <;> norm_num

theorem Cone7.crossed_nonneg (s : Cone7 A B) (t : Cone7 N E) :
    0 ≤ crossed A B N E :=
  add_nonneg (mul_nonneg s.p t.n) (mul_nonneg s.n t.p)

theorem Cone7.span_nonneg (s : Cone7 A B) : 0 ≤ spanSeven A B := add_nonneg s.a s.g

theorem Cone7.gap_lower (s : Cone7 A B) (t : Cone7 N E) :
    16*spanSeven A B*spanSeven N E ≤ sevenGap A B N E :=
  le_add_of_nonneg_right (add_nonneg (s.residual_nonneg t)
    (mul_nonneg (by norm_num) (s.crossed_nonneg t)))

theorem Cone7.gap_nonneg (s : Cone7 A B) (t : Cone7 N E) : 0 ≤ sevenGap A B N E :=
  le_trans (mul_nonneg (mul_nonneg (by norm_num) s.span_nonneg) t.span_nonneg)
    (s.gap_lower t)

theorem Cone7.zero_imp (s : Cone7 A B) (t : Cone7 N E) (h : sevenGap A B N E = 0) :
    spanSeven A B = 0 ∨ spanSeven N E = 0 := by
  by_contra! ne
  have a := lt_of_le_of_ne s.span_nonneg (Ne.symm ne.1)
  have b := lt_of_le_of_ne t.span_nonneg (Ne.symm ne.2)
  exact (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) a) b)
    (s.gap_lower t)).ne' h

end

omit [DecidableEq κ] in
theorem cubic_zero_left (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : Cubic A B) (N E : Sq κ) : sevenGap A B N E = 0 := by
  obtain ⟨b,c,d,e,f,g,i,k⟩ := cubic_coord ha hb h
  simp [sevenGap,sevenResidual,crossed,spanSeven,chiral,r₁,r₂,r₃,r₄,r₅,r₆,r₇,
    ← b,← c,← d,← e,← f,← g,← i,k,two_mul]

omit [DecidableEq κ] in
theorem cubic_zero_right (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : Cubic A B) (N E : Sq κ) : sevenGap N E A B = 0 := by
  obtain ⟨b,c,d,e,f,g,i,k⟩ := cubic_coord ha hb h
  simp [sevenGap,sevenResidual,crossed,spanSeven,chiral,r₁,r₂,r₃,r₄,r₅,r₆,r₇,
    ← b,← c,← d,← e,← f,← g,← i,k,two_mul]

end FormalResearch.Quantum.Renyi
