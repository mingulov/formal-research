import FormalResearch.Discrete.PackedArcArithmetic

/-!
# Every contributing pair passes all five carry tests
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {m n a b h d : ℕ}

theorem arc_no_carry (x : a≤m) (p : (m.choose a : K)≠0)
    (k : ℕ) (e : 0<k) :
    m/3^k=a/3^k+(m-a)/3^k := by
  have g : ¬3∣m.choose a := fun y => p ((CharP.cast_eq_zero_iff K 3 _).mpr y)
  have r := Nat.factorization_eq_zero_of_not_dvd g
  let b := Nat.log 3 m+k+1
  rw [Nat.factorization_choose (b:=b) (by decide) x (by unfold b;omega),card_eq_zero] at r
  have w : ¬3^k≤a%3^k+(m-a)%3^k := by
    intro y
    have u : k ∈ {i ∈ Ico 1 b | 3 ^ i ≤ a % 3 ^ i + (m-a) % 3 ^ i} := mem_filter.mpr (And.intro (mem_Ico.mpr
      (show 1≤k ∧ k<b by unfold b;omega)) y)
    rw [r] at u
    exact notMem_empty _ u
  conv_lhs => rw [← Nat.add_sub_of_le x,Nat.add_div (by positivity),if_neg w,add_zero]

theorem arc_fit (i : a≤m) (j : b≤n)
    (x : (m.choose a : K)≠0) (y : (n.choose b : K)≠0)
    (v : m+n=h+d) (u : a+b=d) : arcFits m n h d=true := by
  have w (k : ℕ) (e : 0<k) : m/3^k+n/3^k≤h/3^k+d/3^k := by
    rw [arc_no_carry i x k e,arc_no_carry j y k e,add_add_add_comm,add_comm,
      ← show m-a+(n-b)=h by omega,← u]
    exact Nat.add_le_add Nat.div_add_div_le_add_div Nat.div_add_div_le_add_div
  simp only [arcFits,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨w 1 (by decide),w 2 (by decide)⟩,w 3 (by decide)⟩,w 4 (by decide)⟩,w 5 (by decide)⟩

end FormalResearch.Discrete.Tight.Packed
