import FormalResearch.Discrete.PackedBeamNegative

/-!
# The mixed reciprocal identity
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] {x : Fin 6 → K} {B C : K}

omit [CharP K 3] in
theorem beam_mirror (L y z : K) (n : y≠z) :
    ((y-z)*L-z)^2*(y-z)⁻¹ + ((z-y)*L-y)^2*(z-y)⁻¹ =
      -(2*L+1)*(z+y) := by
  rw [← neg_sub z y,inv_neg]
  have e := sub_ne_zero.mpr n.symm
  field_simp
  ring

theorem beam_mixed_negative (p : BeamCentered x B C) (L : K) :
    (∑ t ∈ beamEdges, ((x t.2-x t.1)*L-x t.1)^2*(x t.2-x t.1)⁻¹)=0 := by
  let F (t : BeamSlot) := ((x t.2-x t.1)*L-x t.1)^2*(x t.2-x t.1)⁻¹
  apply beam_cancel
  change (∑ t ∈ beamEdges, F t)+(∑ t ∈ beamEdges, F t)=0
  nth_rw 1 [← beam_swap F]
  rw [← sum_add_distrib]
  have m (t : BeamSlot) (e : t∈beamEdges) :
      F t.swap+F t= -(2*L+1)*(x t.2+x t.1) :=
    beam_mirror L _ _ (fun y => (mem_filter.mp e).2 (p.injective y))
  rw [sum_congr rfl m,← mul_sum]
  simpa using congrArg (fun z : K => -(2*L+1)*z) (beam_add_edges p 1 (by decide))

end FormalResearch.Discrete.Tight.Packed
