import FormalResearch.Discrete.PackedArcRead

/-!
# Full interpolation, with no degree restriction on the side check
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]

omit [CharP K 3] in
theorem arc_interpolate (q : Fintype.card K=729) (f : K → K) (x : K) :
    ∑ a : K, f a * (1-(x-a)^728) = f x := by
  rw [sum_eq_single_of_mem x (mem_univ x)]
  · simp
  intro a _ r
  have u : (x-a)^728=1 := by
    simpa only [q] using FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr r.symm)
  rw [u,sub_self,mul_zero]

omit [CharP K 3] [Fintype K] in
theorem arc_delta (x a : K) :
    (x-a)^728 = (-a)^728 + ∑ i ∈ Icc 1 728, x^i * (-a)^(728-i) * ((728:ℕ).choose i : K) := by
  rw [sub_eq_add_neg,add_pow,show range (728+1)=insert 0 (Icc 1 728) from by
    ext j;simp;omega,sum_insert (by simp)]
  simp

omit [CharP K 3] in
theorem arc_expand (q : Fintype.card K=729) (f : K → K) :
    ∃ c : ℕ → K, ∀ x, arcPoly c x=f x-f 0 := by
  let g (i : ℕ) (a : K) := -(f a * (-a)^(728-i) * ((728:ℕ).choose i : K))
  refine ⟨fun i => ∑ a : K, g i a,?_⟩
  intro x
  rw [← arc_interpolate q f x,← arc_interpolate q f 0,← sum_sub_distrib]
  simp only [arcPoly,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [arc_delta,zero_sub]
  rw [show ∀ u v t : K, u*(1-(v+t))-u*(1-v)= -u*t by intros;ring,mul_sum]
  exact sum_congr rfl (fun i _ => by unfold g;ring)

end FormalResearch.Discrete.Tight.Packed
