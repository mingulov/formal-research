import FormalResearch.Discrete.PackedArcBlock78

/-!
# No complementary pair of coefficients survives
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- After the 78 steps no positive exponent and its complementary
exponent both survive. No restriction on their multipliers is needed. -/
theorem arc_pairs :
    pivotTest (fun i => arcSet78.testBit i || arcSet78.testBit (arcMate 728 i)) 728 =
      true := by decide

variable {K : Type} [Field K] [CharP K 3] {c : ℕ → K}

theorem arc_contradiction (cl : ArcClosed c) (r : ArcRelations c)
    (w : ℕ → K) (p : ∑ i ∈ Icc 1 728, c i*w i *
      (c (arcMate 728 i)*w (arcMate 728 i))=1) : False := by
  have a := arc_clear78 cl r
  apply one_ne_zero (α:=K)
  refine p.symm.trans (sum_eq_zero ?_)
  intro i hi
  have d := pivot_test arc_pairs i hi
  rw [Bool.or_eq_true] at d
  rcases d with e|e
  · rw [a i e,zero_mul,zero_mul]
  rw [a _ e,zero_mul,mul_zero]

end FormalResearch.Discrete.Tight.Packed
