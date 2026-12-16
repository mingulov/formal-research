import FormalResearch.Discrete.PackedArcAtom

/-!
# Projection onto an ordinary translation coefficient
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3]
  {m n h d : ℕ}

theorem arc_ordinary (q : Fintype.card K=729) (p : h≤728) (u : d≤728)
    (r : h+d<1456) (y : m+n=h+d ∨ m+n+728=h+d) :
    ∑ v : K, v^(728-h)*(arcRow m v*arcRow n v) = -(arcCoeff m n h d:K) := by
  have a : (∑ v : K, v^(728-h)*(arcRow m v*arcRow n v))=
      ∑ t ∈ Icc 1 728, if m+n=h+d ∧ t≤d then
        -(arcPart m t*arcPart n (d-t):K) else 0 := by
    simp only [arcRow,Finset.sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro t ht
    rw [sum_comm,arc_fold q p u y ht]
  rw [a]
  rcases y with e|e
  · simp only [e,true_and,← sum_filter]
    rw [show {t ∈ Icc 1 728 | t≤d}=Icc 1 d by ext;simp;omega,
      arc_normal e r,sum_neg_distrib]
  have w : ¬(m==728 && n==728)=true := by
    simp only [Bool.and_eq_true,beq_iff_eq];omega
  have z : m+n≠h+d := by omega
  simp [arcCoeff,w,z]

end FormalResearch.Discrete.Tight.Packed
