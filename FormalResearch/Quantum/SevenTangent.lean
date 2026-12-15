import FormalResearch.Quantum.SevenSmooth
import FormalResearch.Quantum.SevenFixed
import FormalResearch.Quantum.SevenBends
import FormalResearch.Quantum.SevenBendsMixed

/-!
# All thirteen tangent inequalities

Two aggregate tests control the deficits of the second and sixth
moments. The other coordinates come from commutator squares.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem envelope {t : ℝ} (l : Offset) (ht : 0 ≤ t) (h₁ : 0 ≤ inEven l t)
    (h₂ : 0 ≤ inOdd l t) (c : 0 ≤ l.c) (cd : l.d ≤ l.c)
    (e : 0 ≤ l.e) (f : 0 ≤ l.f) (g : 0 ≤ l.g) : 0 ≤ l.a ∧ 0 ≤ l.b := by
  unfold inEven at h₁
  unfold inOdd at h₂
  have m : 0 ≤ (3+10*t)*l.a - l.b := by
    linarith only [h₁,mul_nonneg ht c,mul_nonneg ht (sub_nonneg.mpr cd),e,g]
  have n : 0 ≤ (10+3*t)*l.b - 9*t*l.a := by
    linarith only [h₂,mul_nonneg ht h₁,mul_nonneg (sq_nonneg t) c,
      mul_nonneg (sq_nonneg t) (sub_nonneg.mpr cd),mul_nonneg ht e,mul_nonneg ht f,
      mul_nonneg ht g]
  have a : 0 ≤ l.a := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 30+100*t+30*t^2 by positivity)
    linarith only [n,mul_nonneg (show 0 ≤ 10+3*t by positivity) m]
  refine ⟨a,?_⟩
  apply nonneg_of_mul_nonneg_right _ (show 0 < 10+3*t by positivity)
  linarith only [n,mul_nonneg ht a]

theorem Side.positive_delta {t : ℝ} (s : Side A B (h t)) (ht : 0 ≤ t) :
    (delta (portrait A B) t).Positive := by
  have c := s.cone
  let l := delta (portrait A B) t
  have u : 0 ≤ l.c ∧ l.d ≤ l.c := by
    have i := c.a
    have j := c.b
    unfold r₁ at i
    unfold r₂ at j
    simp only [l,delta,portrait]
    constructor <;> linarith
  obtain ⟨a,b⟩ := envelope l ht s.smoothEven s.smoothOdd u.1 u.2 c.c c.d c.f
  exact ⟨a,b,u.1,s.nonneg_d,c.c,c.d,c.f⟩

theorem Side.tangent {t : ℝ} (s : Side A B (h t)) (ht : 0 ≤ t) :
    Tangent (delta (portrait A B) t) t :=
  ⟨s.positive_delta ht,s.gramA,s.gramB,s.bend₀,s.bend₁,s.bend₂,s.bend₃⟩


end FormalResearch.Quantum.Renyi.Lower.Seven

