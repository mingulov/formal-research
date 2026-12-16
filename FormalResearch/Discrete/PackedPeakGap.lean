import FormalResearch.Discrete.PackedPeakNorm

/-!
# The scalar minimum, its gap and all equality cases
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {T : K →+ Trice} {A B : K}

theorem peak_attained (q : Fintype.card K=729) (r : PeakReader T)
    (p : PeakOptimal A B) : stripMass (peakForm T A B) 0=189 := by
  obtain ⟨t,h⟩ := peak_root q
  obtain ⟨i,w⟩ := six_root (K:=K) (by rw [q];decide)
  obtain ⟨c,n,y⟩ := p
  refine Eq.trans ?_ (peak_count q r h w).1
  let E := Equiv.mulLeft₀ c n
  refine Fintype.sum_equiv E _ _ ?_
  intro z
  have u : peakForm T A B z=0 ↔ peakQ T (c*z)=0 := by
    rcases y with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [peakForm,peakQ,mul_pow,mul_pow,neg_mul,← sub_eq_add_neg]
    rw [peakForm,peakQ,mul_pow,mul_pow,neg_mul,neg_add_eq_sub,← neg_sub,map_neg,neg_eq_zero]
  change stripWeight (peakForm T A B z) 0=stripWeight (peakQ T (c*z)) 0
  simp only [stripWeight,u]

theorem peak_scalar_gap (q : Fintype.card K=729) (r : PeakReader T)
    (A : K) (g : B^27=B) :
    (stripMass (peakForm T A B) 0=189 ∧ A^28=B^10 ∧ B≠0) ∨
    (225≤stripMass (peakForm T A B) 0 ∧ ¬(A^28=B^10 ∧ B≠0)) := by
  rw [← peak_norm_iff q g]
  by_cases d : PeakOptimal A B
  · exact Or.inl ⟨peak_attained q r d,d⟩
  exact Or.inr ⟨le_of_not_gt fun h => d (peak_optimal q r g h),d⟩

end FormalResearch.Discrete.Tight.Packed
