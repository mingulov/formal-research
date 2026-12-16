import FormalResearch.Discrete.PackedBeamPositive

/-!
# Reciprocal moments of the differences
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K} {B C : K}

theorem beam_add_edges (p : BeamCentered x B C) (n : ℕ) (e : n≤4) :
    (∑ t ∈ beamEdges, (x t.2+x t.1)^n)=0 := by
  have v : n+2≤Fintype.card (Fin 6) := by rw [Fintype.card_fin];omega
  rw [beam_split,Fintype.sum_prod_type]
  simp only [fun j => six_shift p.moments (x j) n v,sum_const_zero,plane_double,
    show ∀ i, (-x i)^n=(-1)^n*x i^n from fun i => by rw [← mul_pow,neg_one_mul],
    ← mul_sum,p.moments n v,mul_zero,sub_zero]

theorem beam_even_negative (p : BeamCentered x B C) (n : ℕ) (e : n≤4) :
    (∑ t ∈ beamEdges, ((x t.2-x t.1)⁻¹)^(2*n))=0 := by
  apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr p.regular))
  rw [mul_zero,mul_sum]
  have m (t : BeamSlot) (g : t∈beamEdges) :
      (-B)^n*((x t.2-x t.1)⁻¹)^(2*n)=((x t.2+x t.1)^n)^3 := by
    have v := (mem_filter.mp g).2
    have f : x t.2-x t.1≠0 := sub_ne_zero.mpr fun y => v (p.injective y.symm)
    rw [pow_mul,← mul_pow,← beam_difference p v,inv_pow,mul_comm _ ((x t.2+x t.1)^3),
      mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ f),mul_one,pow_right_comm]
  rw [sum_congr rfl m,← sum_pow_char,beam_add_edges p n e,zero_pow (by decide)]

theorem beam_cancel {a : K} (z : a+a=0) : a=0 := by
  rwa [plane_double,neg_eq_zero] at z

theorem beam_odd_negative (x : Fin 6 → K) (n : ℕ) (e : Odd n) :
    (∑ t ∈ beamEdges, ((x t.2-x t.1)⁻¹)^n)=0 := by
  have w := beam_swap (fun t => ((x t.2-x t.1)⁻¹)^n)
  apply beam_cancel
  nth_rw 1 [← w]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro t _
  change ((x t.1-x t.2)⁻¹)^n+((x t.2-x t.1)⁻¹)^n=0
  rw [← neg_sub (x t.2) (x t.1),inv_neg,e.neg_pow,neg_add_cancel]

end FormalResearch.Discrete.Tight.Packed
