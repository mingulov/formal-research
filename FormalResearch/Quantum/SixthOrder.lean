import FormalResearch.Quantum.SixthGram

/-!
# Positivity and rigidity of the six Gram gaps

The second and third Gram squares record the cubic identity and
commutation. The aggregate needs a separate positivity proof: one
coefficient in its six-gap expansion would be negative.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}

section
omit [DecidableEq ι]

structure Cone (A B : Sq ι) : Prop where
  a : 0 ≤ g₁ A B
  b : 0 ≤ g₂ A B
  c : 0 ≤ g₃ A B
  d : 0 ≤ g₄ A B
  e : 0 ≤ g₅ A B
  f : 0 ≤ g₆ A B

def spanSix (A B : Sq ι) := sixU A B - sixQ A B

theorem span_identity (A B : Sq ι) :
    5*spanSix A B =
      6*g₁ A B + g₂ A B + 4*g₃ A B + 2*g₄ A B + 2*g₅ A B + 6*g₆ A B := by
  unfold spanSix g₁ g₂ g₃ g₄ g₅ g₆
  ring

theorem Cone.span_nonneg (h : Cone A B) : 0 ≤ spanSix A B := by
  linarith [span_identity A B,h.a,h.b,h.c,h.d,h.e,h.f]

end

theorem Cone.rigid (h : Cone A B) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (e : spanSix A B = 0) : Cubic A B := by
  have two : g₂ A B = 0 := by
    linarith [span_identity A B,h.a,h.b,h.c,h.d,h.e,h.f]
  have three : g₃ A B = 0 := by
    linarith [span_identity A B,h.a,h.b,h.c,h.d,h.e,h.f]
  have cub := sub_eq_zero.mp ((gram_nonneg _).2 ((g_two ha hb).trans two))
  have com := sub_eq_zero.mp ((gram_nonneg _).2 ((g_three ha hb).trans three))
  refine ⟨?_,by simpa only [pow_succ,pow_zero,Matrix.one_mul] using cub.symm⟩
  apply sub_eq_zero.mp
  apply (gram_nonneg (A*B-B*A)).2
  rw [commutator_trace ha hb]
  have hc : v A B = u A B := by
    unfold v u
    rw [← com]
  rw [hc,sub_self,mul_zero]

theorem cubic_span (h : Cubic A B) : spanSix A B = 0 := by
  have r : B^6 = A^4 * B^2 := by
    rw [show 6 = 3*2 by decide,pow_mul,h.2,(h.1.pow_left 2).mul_pow,← pow_mul]
  simpa only [spanSix,sixU,sixQ,sub_eq_zero,pow_succ,pow_zero,Matrix.one_mul,
    ← Matrix.mul_assoc]
    using congrArg (fun Z : Sq ι => Z.trace.re) r.symm

omit [DecidableEq ι] in
theorem Cone.nonneg (s : Cone A B) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    0 ≤ six A B := by
  have u := (gram_nonneg (A*A*B)).1
  have w := (gram_nonneg (A*B*A)).1
  have x := (gram_nonneg (A*B*B)).1
  have q := (gram_nonneg (B*B*B)).1
  have r := (gram_nonneg (A*B*B+B*A*B)).1
  rw [g_add ha hb] at r
  simp only [conjTranspose_mul,ha.eq,hb.eq,← Matrix.mul_assoc,
    rotate_baaaab,rotate_abaaba,rotate_bbaabb] at u w x q
  have p := s.a
  have t := s.e
  have f := s.f
  unfold g₁ at p
  unfold g₅ at t
  unfold g₆ at f
  change 0 ≤ sixU A B at u
  change 0 ≤ sixW A B at w
  change 0 ≤ sixX A B at x
  change 0 ≤ sixQ A B at q
  unfold six
  linarith

theorem cone_of_psd (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) : Cone A B := by
  constructor
  · have t := add_nonneg (cross_nonnegative hp hn (B*B)) (cross_nonnegative hn hp (B*B))
    rw [g_one hb] at t
    linarith
  · rw [← g_two ha hb]
    exact (gram_nonneg _).1
  · rw [← g_three ha hb]
    exact (gram_nonneg _).1
  · rw [← g_four ha hb]
    exact (gram_nonneg _).1
  · have t := add_nonneg (cross_nonnegative hp hn (A*B+B*A))
      (cross_nonnegative hn hp (A*B+B*A))
    rw [g_five ha hb] at t
    linarith
  · have t := add_nonneg (cross_nonnegative hp hp (A*B-B*A))
      (cross_nonnegative hn hn (A*B-B*A))
    rw [g_six ha hb] at t
    linarith

end FormalResearch.Quantum.Renyi
