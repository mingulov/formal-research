import FormalResearch.Discrete.PackedBeamIncidence

/-!
# The minimum distance is attained
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {x : Fin 6 → K}

theorem beam_pair_weight (h : Function.Injective x) :
    beamWeight (beamPacket x 0 beamPair) = 30 := by
  rw [beam_weight]
  let A := {p : Kˣ × K // beamPacket x 0 beamPair p.1 p.2≠0}
  let B := ↥(beamEdges.image (beamMarks x))
  let F : A → B := fun z =>
    ⟨((z.val.1:K),z.val.2),(beam_indicator h z.val).mp z.property⟩
  have y : Function.Bijective F := by
    constructor
    · intro p q e
      exact Subtype.ext (Prod.ext
        (Units.ext (congrArg (fun t : B => t.val.1) e))
        (congrArg (fun t : B => t.val.2) e))
    intro p
    have e : p.val.1≠0 := by
      obtain ⟨t,g,v⟩ := mem_image.mp p.property
      rw [← v]
      exact sub_ne_zero.mpr fun j => (mem_filter.mp g).2 (h j.symm)
    let z : Kˣ × K := (Units.mk0 p.val.1 e,p.val.2)
    exact ⟨⟨z,(beam_indicator h z).mpr p.property⟩,Subtype.ext rfl⟩
  rw [Fintype.card_of_bijective y]
  unfold B
  rw [Fintype.card_coe,card_image_of_injective _ (beam_marks h),beam_edges]

variable [CharP K 3]

/-- Minimum distance of the packet code, not of the restricted scalar family. -/
theorem beam_exact (q : 30≤Fintype.card K) (p : Moments x) (h : Function.Injective x) :
    IsLeast {n | ∃ (c : K) (G : K → K → K), 0<n ∧ beamWeight (beamPacket x c G)=n} 30 := by
  refine ⟨⟨0,beamPair,by decide,beam_pair_weight h⟩,?_⟩
  rintro n ⟨c,G,r,e⟩
  rw [← e] at r ⊢
  apply beam_distance q p h
  by_contra! y
  simp [beamWeight,beamMass,y] at r

end FormalResearch.Discrete.Tight.Packed
