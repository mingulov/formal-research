import FormalResearch.Discrete.PackedArcIndicator

/-!
# The exceptional top coefficient and the full product identity
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] {h d m n : ℕ}

theorem arc_high (q : Fintype.card K=729) (r : h+d=728) (x : d∈Icc 1 728) :
    ∑ v : K, v^(728-h)*(arcRow 728 v*arcRow 728 v) =
      -(arcCoeff 728 728 h d:K) := by
  have u := mem_Icc.mp x
  have a : (∑ v : K, v^(728-h)*arcRow 728 v)= -(arcPart 728 d:K) := by
    simp only [arcRow,mul_sum]
    rw [sum_comm]
    have f (b : ℕ) (w : b∈Icc 1 728) :
        (∑ v : K, v^(728-h)*(v^(728-b)*arcPart 728 b))=
        if b=d then -(arcPart 728 b:K) else 0 := by
      rw [mem_Icc] at w
      simp only [← mul_assoc,← pow_add,← Finset.sum_mul]
      rw [arc_short_sum q (by omega)]
      simp only [show 728-h+(728-b)=728 ↔ b=d by omega]
      split <;> simp
    rw [sum_congr rfl f,sum_ite_eq',if_pos x]
  simp only [arc_indicator q,mul_neg,sum_neg_distrib,a,neg_neg]
  rw [arcCoeff,if_pos (by decide),← CharP.cast_eq_mod K 3,Nat.cast_mul,Nat.cast_mul,
    arc_bin,show (2:ℕ)=1+1 by rfl,Nat.cast_add,Nat.cast_one,plane_double,
    neg_one_mul,neg_mul,neg_neg]
  rfl

theorem arc_product (q : Fintype.card K=729) (p : h≤728) (u : d∈Icc 1 728)
    (a : 728≤h+d) (b : h+d<1456) (i : m∈Icc 1 728) (j : n=arcMate (h+d) m) :
    ∑ v : K, v^(728-h)*(arcRow m v*arcRow n v) = -(arcCoeff m n h d:K) := by
  have v := mem_Icc.mp u
  rw [mem_Icc] at i
  unfold arcMate at j
  by_cases e : m+n≤h+d
  · exact arc_ordinary q p v.2 b (by omega)
  obtain ⟨rfl,rfl,w⟩ : m=728 ∧ n=728 ∧ h+d=728 := by omega
  exact arc_high q w u

end FormalResearch.Discrete.Tight.Packed
