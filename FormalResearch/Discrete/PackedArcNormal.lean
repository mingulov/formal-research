import FormalResearch.Discrete.PackedArcExpand

/-!
# Soundness of the pruned binomial convolution
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {m n a b h d : ℕ}

def arcPart (m a : ℕ) : K := (m.choose a : K) * (arcMoment a : K)

theorem arc_bin (m a : ℕ) : (arcBin m a:K)=(m.choose a:K) := by
  rw [arcBin,pivot_binom,← CharP.cast_eq_mod K 3]

theorem arc_term (m n d a : ℕ) :
    (arcTerm m n d a:K)=arcPart m a*arcPart n (d-a) := by
  unfold arcTerm arcPart
  split
  · next y =>
    simp only [Bool.or_eq_true,beq_iff_eq] at y
    rcases y with y|y <;> simp [y]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,arc_bin,arc_bin]
  ring

theorem arc_small (w : a<5) : arcMoment a=0 := by
  interval_cases a <;> decide

omit [CharP K 3] in
theorem arc_part_active (e : (arcPart m a:K)≠0) :
    5≤a ∧ a≤m ∧ (m.choose a:K)≠0 := by
  refine ⟨?_,?_,?_⟩
  · by_contra! v;exact e (by simp [arcPart,arc_small v])
  · by_contra! v;exact e (by simp [arcPart,Nat.choose_eq_zero_of_lt v])
  intro v;exact e (by simp [arcPart,v])

theorem arc_normal (e : m+n=h+d) (u : h+d<1456) :
    (arcCoeff m n h d:K)=∑ a ∈ Icc 1 d, arcPart m a*arcPart n (d-a) := by
  have w : ¬(m==728 && n==728)=true := by
    simp only [Bool.and_eq_true,beq_iff_eq];omega
  rw [arcCoeff,if_neg w]
  split
  · rw [arcRaw,← CharP.cast_eq_mod K 3,pivot_total,Nat.cast_sum]
    exact sum_congr rfl fun i _ => arc_term _ _ _ _
  next p =>
    rw [Nat.cast_zero]
    symm
    apply sum_eq_zero
    intro a ha
    rw [mem_Icc] at ha
    by_contra b
    obtain ⟨x,y⟩ := mul_ne_zero_iff.mp b
    obtain ⟨s,v,i⟩ := arc_part_active x
    obtain ⟨t,r,j⟩ := arc_part_active y
    have z := arc_fit v r i j e (by omega)
    exact p (by simp [e,z,show 10≤d by omega])

end FormalResearch.Discrete.Tight.Packed
