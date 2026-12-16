import FormalResearch.Discrete.PackedArcWeight

/-!
# Selecting one coefficient in the translation variable
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3]
  {m n h d a b : ℕ}

theorem arc_short_sum (q : Fintype.card K=729) (u : n<1456) :
    (∑ v : K, v^n)=if n=728 then -1 else 0 := by
  by_cases p : n=0
  · rw [p,if_neg (by decide)]
    simp only [pow_zero,sum_const,card_univ,nsmul_eq_mul,q,mul_one]
    rw [CharP.cast_eq_mod K 3]
    exact Nat.cast_zero
  rw [arc_power_sum q (by omega)]
  simp only [show 728∣n ↔ n=728 by omega]

theorem arc_atom (q : Fintype.card K=729) (p : h≤728) (u : d≤728)
    (y : m+n=h+d ∨ m+n+728=h+d) (x : a∈Icc 1 728) (z : b∈Icc 1 728) :
    (∑ v : K, v^(728-h)*(v^(m-a)*arcPart m a*(v^(n-b)*arcPart n b))) =
      if m+n=h+d ∧ a≤d ∧ b=d-a then -(arcPart m a*arcPart n b:K) else 0 := by
  rw [mem_Icc] at x z
  by_cases r : a≤m
  · by_cases t : b≤n
    · have w (v : K) :
          v^(728-h)*(v^(m-a)*arcPart m a*(v^(n-b)*arcPart n b)) =
          (arcPart m a*arcPart n b)*v^(728-h+(m-a)+(n-b)) := by
        rw [pow_add,pow_add];ring
      simp only [w,← mul_sum]
      rw [arc_short_sum q (by omega)]
      simp only [show 728-h+(m-a)+(n-b)=728 ↔ m+n=h+d ∧ a≤d ∧ b=d-a by omega]
      split <;> simp
    simp [arcPart,Nat.choose_eq_zero_of_lt (by omega : n<b)]
  simp [arcPart,Nat.choose_eq_zero_of_lt (by omega : m<a)]

theorem arc_fold (q : Fintype.card K=729) (p : h≤728) (u : d≤728)
    (y : m+n=h+d ∨ m+n+728=h+d) (x : a∈Icc 1 728) :
    (∑ b ∈ Icc 1 728, ∑ v : K, v^(728-h)*
      (v^(m-a)*arcPart m a*(v^(n-b)*arcPart n b))) =
      if m+n=h+d ∧ a≤d then -(arcPart m a*arcPart n (d-a):K) else 0 := by
  rw [sum_congr rfl (fun b t => arc_atom q p u y x t)]
  by_cases t : m+n=h+d ∧ a≤d
  · simp only [t.1,t.2,true_and,sum_ite_eq',if_true]
    split
    · rfl
    · next z =>
      rw [show d-a=0 by rw [mem_Icc] at z;omega,arc_part_zero,mul_zero,neg_zero]
  have v (b : ℕ) : ¬(m+n=h+d ∧ a≤d ∧ b=d-a) := fun e => t ⟨e.1,e.2.1⟩
  simp [v,t]

end FormalResearch.Discrete.Tight.Packed
