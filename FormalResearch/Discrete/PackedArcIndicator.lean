import FormalResearch.Discrete.PackedArcOrdinary

/-!
# The top orbit row is a negative indicator
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] {h d : ℕ}

theorem arc_indicator (q : Fintype.card K=729) (v : K) :
    arcRow 728 v*arcRow 728 v= -arcRow 728 v := by
  obtain ⟨t,r⟩ := peak_root q
  obtain ⟨i,p⟩ := six_root (K:=K) (by rw [q];decide)
  let x (j : Fin 6) := sixSeed i t j+v
  have e : ∀ j, x j≠0 → x j^728=1 := by
    intro j a
    simpa only [q] using FiniteField.pow_card_sub_one_eq_one _ a
  have g : arcRow 728 v=∑ j, (x j^728-1) := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      show ((6:ℕ):K)=0 by rw [CharP.cast_eq_mod K 3];exact Nat.cast_zero,sub_zero]
    exact (arc_row r p le_rfl v).symm
  by_cases a : ∃ j, x j=0
  · obtain ⟨j,a⟩ := a
    have w : arcRow 728 v= -1 := by
      rw [g,sum_eq_single_of_mem j (mem_univ j),a,zero_pow (by decide),zero_sub]
      intro k _ b
      have z : x k≠0 := fun w => b (arc_seed r p (add_right_cancel (w.trans a.symm)))
      rw [e k z,sub_self]
    rw [w];ring
  push Not at a
  have w : arcRow 728 v=0 := by
    rw [g]
    exact sum_eq_zero fun j _ => sub_eq_zero.mpr (e j (a j))
  rw [w,mul_zero,neg_zero]

end FormalResearch.Discrete.Tight.Packed
