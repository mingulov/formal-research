import FormalResearch.Discrete.PackedDefectStatic

/-!
# Exactly four slopes land in every proper scalar norm kernel
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]

theorem defect_kernel_exact (q : Fintype.card K=81) (B : normFixed K 2 →+ Trice)
    (t : ∃ a, B (defectRoot a)≠0) :
    #{a : DefectSlope K | B (defectRoot a)=0} = 4 := by
  apply le_antisymm (defect_kernel q B t)
  obtain ⟨a,p⟩ := t
  have s : Fintype.card (normFixed K 2)=9 :=
    six_nine (K:=K) (by rw [q];decide)
  have e := defect_affine_count B (defectRoot a) p (fun _ => map_add B _ _)
  simp only [sum_boole,Nat.cast_id,s] at e
  let Z := univ.filter (fun y : normFixed K 2 => ¬B y=0)
  have h : Z.card=6 := by
    have d := card_filter_add_card_filter_not (s:=univ)
      (fun y : normFixed K 2 => B y=0)
    rw [card_univ,s] at d
    unfold Z
    omega
  let W := univ.filter (fun v : DefectSlope K => ¬B (defectRoot v)=0)
  have g : (W : Set (DefectSlope K)).MapsTo defectRoot Z := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have v : W.card≤12 := by
    rw [card_eq_sum_card_fiberwise g]
    refine (sum_le_sum (fun y _ => defect_root_fiber W y)).trans ?_
    rw [sum_const,h]
    decide
  have d := card_filter_add_card_filter_not (s:=univ)
    (fun v : DefectSlope K => B (defectRoot v)=0)
  rw [card_univ,defect_slope_count q] at d
  unfold W at v
  omega

end FormalResearch.Discrete.Tight.Packed
