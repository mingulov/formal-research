import FormalResearch.Discrete.PackedBeamHoles

/-!
# Ordered unequal slots
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev BeamSlot := Fin 6 × Fin 6

def beamEdges := univ.filter (fun t : BeamSlot => t.1≠t.2)

theorem beam_edges : beamEdges.card=30 := by decide

variable {K : Type} [Field K]

theorem beam_split (F : BeamSlot → K) :
    ∑ p ∈ beamEdges, F p = (∑ p, F p) - ∑ i, F (i,i) := by
  rw [eq_sub_iff_add_eq]
  have e : ∑ p ∈ univ.filter (fun t : BeamSlot => ¬t.1≠t.2), F p=∑ i, F (i,i) := by
    rw [sum_filter,Fintype.sum_prod_type]
    simp only [not_not,sum_ite_eq,mem_univ,if_true]
  rw [← e,beamEdges,sum_filter_add_sum_filter_not]

theorem beam_swap (F : BeamSlot → K) :
    ∑ p ∈ beamEdges, F p.swap = ∑ p ∈ beamEdges, F p := by
  rw [beam_split,beam_split]
  simp only [Prod.swap_prod_mk]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)

theorem beam_expand (L y z : K) (a b : ℕ) :
    ((z-y)*L-y)^a * (z-y)^b =
    ∑ i ∈ range (a+1), ∑ j ∈ range (b+1),
      ((a.choose i : K)*(b.choose j : K)*L^i*(-L-1)^(a-i)*(-1)^(b-j)) *
        (z^(i+j)*y^(a-i+(b-j))) := by
  rw [show (z-y)*L-y=z*L+y*(-L-1) by ring,show z-y=z+y*(-1) by ring,
    add_pow,add_pow,Finset.sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [mul_pow,pow_add];ring

end FormalResearch.Discrete.Tight.Packed
