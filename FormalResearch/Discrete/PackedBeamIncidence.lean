import FormalResearch.Discrete.PackedBeamShift

/-!
# A single ordered-pair incidence word
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {x : Fin 6 → K}

def beamPair (s t : K) := if s=0 ∧ t=1 then (1:K) else 0

theorem beam_pair (p : Kˣ × K) (t : BeamSlot) :
    beamPair ((p.2+x t.1)/(p.1:K)) ((p.2+x t.2)/(p.1:K)) =
      if ((p.1:K),p.2)=(x t.2-x t.1,-x t.1) then 1 else 0 := by
  have e : (p.2+x t.1)/(p.1:K)=0 ∧ (p.2+x t.2)/(p.1:K)=1 ↔
      ((p.1:K),p.2)=(x t.2-x t.1,-x t.1) := by
    rw [div_eq_zero_iff,div_eq_iff p.1.ne_zero,one_mul,Prod.mk.injEq,add_eq_zero_iff_eq_neg]
    constructor
    · rintro ⟨q,h⟩
      have w := q.resolve_right p.1.ne_zero
      exact ⟨by rw [← h,w];ring,w⟩
    rintro ⟨h,w⟩
    exact ⟨Or.inl w,by rw [h,w];ring⟩
  unfold beamPair
  simp only [e]

def beamMarks (x : Fin 6 → K) (t : BeamSlot) := (x t.2-x t.1,-x t.1)

theorem beam_marks (h : Function.Injective x) :
    Function.Injective (beamMarks x) := by
  intro t s e
  have n := h (neg_injective (congrArg Prod.snd e))
  have y : x t.2-x t.1=x s.2-x s.1 := congrArg Prod.fst e
  rw [n] at y
  exact Prod.ext n (h (sub_left_inj.mp y))

theorem beam_indicator (h : Function.Injective x) (p : Kˣ × K) :
    beamPacket x 0 beamPair p.1 p.2≠0 ↔
      ((p.1:K),p.2) ∈ beamEdges.image (beamMarks x) := by
  have y (t) := beam_pair (x:=x) p t
  simp only [beamPacket,zero_add,y]
  constructor
  · intro e
    by_contra b
    apply e
    apply sum_eq_zero
    intro t g
    exact if_neg fun j => b (mem_image.mpr ⟨t,g,j.symm⟩)
  intro e
  obtain ⟨t,g,v⟩ := mem_image.mp e
  unfold beamMarks at v
  rw [sum_eq_single_of_mem t g,if_pos v.symm]
  · exact one_ne_zero
  intro s _ n
  exact if_neg fun j => n (beam_marks h (j.symm.trans v.symm))

end FormalResearch.Discrete.Tight.Packed
