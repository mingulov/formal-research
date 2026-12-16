import FormalResearch.Discrete.PackedBeamPairs

/-!
# Nonnegative mixed moments
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K} {B C : K} {a b : ℕ}

theorem beam_full (p : BeamCentered x B C) (L : K) (g : beamGate a b=true) :
    (∑ t : BeamSlot, ((x t.2-x t.1)*L-x t.1)^a*(x t.2-x t.1)^b) = 0 := by
  simp only [beam_expand]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  rw [← mul_sum,Fintype.sum_prod_type]
  simp only [← Finset.sum_mul,← mul_sum]
  have e := beam_guard g (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))
  rcases e with e|e|e|e
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr e];ring
  · rw [(CharP.cast_eq_zero_iff K 3 _).mpr e];ring
  · rw [beam_holes p _ e];ring
  rw [beam_holes p _ e];ring

theorem beam_positive (p : BeamCentered x B C) (L : K) (g : beamGate a b=true)
    (h : b≠0 ∨ a≤2) :
    (∑ t ∈ beamEdges, ((x t.2-x t.1)*L-x t.1)^a*(x t.2-x t.1)^b) = 0 := by
  rw [beam_split,beam_full p L g]
  by_cases e : b=0
  · have u := h.resolve_left (not_not.mpr e)
    simp only [e,pow_zero,mul_one,sub_self,zero_mul,zero_sub,show ∀ i, (-x i)^a=(-1)^a*x i^a from fun i => by rw [← mul_pow,neg_one_mul],← mul_sum]
    rw [p.moments a (by rw [Fintype.card_fin];omega),mul_zero,neg_zero]
  simp [zero_pow e]

end FormalResearch.Discrete.Tight.Packed
